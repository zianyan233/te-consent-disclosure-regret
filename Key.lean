import Std

/- Yuanhongde Wang. School indices A B C D outside = 0 1 2 3 4.
   Applicant indices i b x z j u = 0 1 2 3 4 5.
   An exhausted list means outside. No result on fuel exhaustion. -/
namespace Disclosure
abbrev Row := List Nat
abbrev Table := List Row
abbrev Cuts := List (Nat × Nat)
abbrev Log := List (Row × Cuts)
def ids : Row := [0,1,2,3,4,5]
def sites : Row := [0,1,2,3]
def q (s : Nat) := if s == 1 then 2 else 1
def order : Table := [[4,5,2,0,1,3],[2,3,4,0,1,5],[0,2,5,4,1,3],[0,1,2,3,4,5]]
def get (v : Row) (a : Nat) := v[a]?.getD 4
def line (p : Table) (a : Nat) := p[a]?.getD []
def pool (pri : Table) (v : Row) (s : Nat) := (line pri s).filter fun a => get v a == s
def score (s a : Nat) := 6 - (line order s).idxOf a
def threshold (v : Row) (s : Nat) :=
  let w := pool order v s
  if w.length == q s then score s (w.getLast?.getD 6) else 0

def da (pri : Table) (yes : Row) : Nat → Table → Row → Cuts → Option (Row × Cuts)
  | 0, _, _, _ => none
  | n+1, p, marked, latest =>
    let v := p.map fun w => w.headD 4
    let out := sites.flatMap fun s => (pool pri v s).drop (q s)
    if out.isEmpty then some (v,latest) else
      let cuts := (out.filter fun a => marked.contains a && yes.contains a).map
        fun a => (a,get v a)
      let marked' := ids.filter fun a =>
        !(out.contains a) && (marked.contains a || out.any fun b => get v a == get v b)
      let p' := ids.map fun a => if out.contains a then (line p a).tail else line p a
      da pri yes n p' marked' (if cuts.isEmpty then latest else cuts)

def rounds (pri : Table) (yes : Row) : Nat → Table → Option Log
  | 0, _ => none
  | n+1, p => do
    let (v,cuts) ← da pri yes 25 p [] []
    if cuts.isEmpty then return [(v,[])]
    let p' := ids.map fun a => (line p a).filter fun s => !(cuts.contains (a,s))
    return (v,cuts) :: (← rounds pri yes n p')

def c : Row := [0,1,2,4]
def other : Row := [0,2,4]
def P : Row := [0,1,2,3]
def R : Row := [0,1,3,2]
def play (pri : Table) (y r : Row) := rounds pri y 25 [r,[1,3],[3,0,2,1],[3,1],[1,0],[2,0]]
def run := play order
def mu : Row := [1,1,2,3,0,4]
def base : Log := [([2,3,1,1,0,4],[(4,1)]),([1,3,2,1,0,4],[(2,3)]),(mu,[])]
def v : Row := [3,4,0,1,1,2]
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

theorem signal : sites.map (fun s => score s 0) = [3,3,6,6] ∧
    sites.map (threshold mu) = [6,2,5,3] := by decide +kernel

theorem histories : run c P = some base ∧ run other P = some base ∧
    run c R = some [(v,[(1,3)]),([0,4,3,1,1,2],[])] ∧
    run other R = some [(v,[(2,3)]),(v,[(0,1)]),(v,[])] := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

def risky : Table := [[0,1],[1,0],[0,1,3],[1,0,3],[1,3,0],R,[1,0,3,2],
                       [1,3,0,2],[1,3,2,0]]
def finalSchool (h : Option Log) : Option Nat := do
  let l ← h
  let (w,_) ← l.getLast?
  return get w 0
/- Verify the awards as well as the strict direction of all nine losses.
   Traverse once; the code 4 denotes outside, not an exhausted run. -/
def adverseAwards := risky.map fun r => finalSchool (run other r)
theorem losses :
    adverseAwards = [some 4, some 4, some 3, some 3, some 3, some 3,
                     some 3, some 3, some 3] ∧
    risky.all (fun r => (finalSchool (run other r)).any fun s => s > 1) = true := by
  have exactTable : adverseAwards =
      [some 4, some 4, some 3, some 3, some 3, some 3, some 3, some 3, some 3] := by
    decide +kernel
  refine ⟨exactTable, ?_⟩
  have h : adverseAwards.all (fun o => o.any fun s => s > 1) = true := by
    rw [exactTable]
    decide
  simpa only [adverseAwards, List.all_map, Function.comp_def] using h

/- Partition every prefix into two sets of explicit losses and two
   analytic exclusions: no A, or BC / BCD after removing A. -/
def prefixes : Nat → Row → Table
  | 0, _ => [[]]
  | n+1, rem => [] :: rem.flatMap fun s =>
      (prefixes n (rem.erase s)).map fun w => s :: w
def reports := prefixes 4 sites
def flat (r : Row) := rounds order other 25 [r,[1],[2],[3],[0],[]]
def excluded (r : Row) : Bool :=
  !(r.contains 0) || (r.erase 0 == [1,2]) || (r.erase 0 == [1,2,3])
def adverse (r : Row) :=
  if risky.contains r then run other r else flat r
def covered (r : Row) : Bool :=
  excluded r || (finalSchool (adverse r)).any (fun s => s > 1)

set_option maxHeartbeats 12000000 in
theorem partition : reports.length = 65 ∧ finalSchool (flat P) = some 1 ∧
    flat P = some [(mu,[])] ∧ reports.all covered = true := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

/- Common prefix of sequential DA. Both B incumbents remain as long
   as j has not been rejected at A. At a possible first A rejection
   the pair b,j would both be busy at A, although C retains one. -/
structure PrefixState where
  intact : Prop
  highC : Prop
  refused : Prop

structure Proposal (s t : PrefixState) : Prop where
  replace : s.intact → ¬ t.intact → s.refused
  threshold : s.highC → t.highC
  contest : s.intact → ¬s.refused → t.refused → ¬s.highC

theorem prefixLock (p : Nat → PrefixState) (n : Nat)
    (start : (p 0).intact ∧ (p 0).highC ∧ ¬(p 0).refused)
    (steps : ∀ t < n, Proposal (p t) (p (t+1))) :
    (p n).intact ∧ (p n).highC ∧ ¬(p n).refused := by
  induction n with
  | zero => exact start
  | succ n ih =>
    have h := ih (fun t ht => steps t (by omega))
    have a := steps n (by omega)
    refine ⟨?_, a.threshold h.2.1, fun r => a.contest h.1 h.2.2 r h.2.1⟩
    exact Classical.byContradiction (fun bad => h.2.2 (a.replace h.1 bad))

#print axioms partition
#print axioms prefixLock

/- A single sequential proposal. The seat map is taken immediately before
   the bid (4 = outside); the bidder must be free. A rejection of j at A
   requires j and b there, in one of the two possible roles. -/
structure Bid (s t : PrefixState) where
  seat : Nat → Nat
  proposer : Nat
  free : seat proposer = 4
  replace : s.intact → ¬t.intact → s.refused
  threshold : s.highC → t.highC
  holds : s.intact → s.highC → seat 1 = 2 ∨ seat 4 = 2
  rivals : s.intact → ¬s.refused → t.refused →
    (proposer = 1 ∧ seat 4 = 0) ∨ (proposer = 4 ∧ seat 1 = 0)

theorem lockedB (p : Nat → PrefixState) (n : Nat)
    (start : (p 0).intact ∧ (p 0).highC ∧ ¬(p 0).refused)
    (bids : ∀ t, t < n → Bid (p t) (p (t+1))) :
    (p n).intact ∧ (p n).highC ∧ ¬(p n).refused := by
  apply prefixLock p n start
  intro k hk
  let b := bids k hk
  refine ⟨b.replace, b.threshold, ?_⟩
  intro hi hn hr hc
  have h := b.free
  have occ := b.holds hi hc
  rcases b.rivals hi hn hr with ⟨e,ha⟩ | ⟨e,ha⟩
  · rw [e] at h
    omega
  · rw [e] at h
    omega

#print axioms lockedB

/- Abstract trajectory certificate. The fields are local consequences of
   the priority and preference comparisons, derived in the paper.
   d: z ranks C above D; a: z ranks B above C.
   seek: x demands C. link: i belongs to an eligible cycle. -/
inductive Seat | A | B | C | D | out deriving DecidableEq
open Seat
structure State where
  i : Seat
  x : Seat
  z : Seat
  u : Seat
  seek : Prop
  link : Prop
def GoodZ (a d : Prop) (s : State) : Prop :=
  s.z = B ∨ (s.z = C ∧ ¬d ∧ ¬a)
def Front (s : State) : Prop :=
  s.z = B ∧ (s.x = B ∨ s.x = D) ∧ s.seek ∧ s.u = out

structure LocalFacts (a d : Prop) (s : State) : Prop where
  atC : s.i = C → Front s → s.link
  direct : s.i = D → s.z = B → s.link
  viaX : s.i = D → s.z = C → ¬ d → ¬ a → s.x = B → s.link
  seats : s.i = D → s.z ≠ B → s.x = B


structure Step (a d : Prop) (s t : State) : Prop where
  keepZ : s.i = C → Front s → s.link → t.i = C → t.z = B
  keepX : s.i = C → Front s → s.link → t.i = C → (t.x = B ∨ t.x = D) ∧ t.seek
  outside : s.u = out → t.u = out
  matched : s.z ≠ out → t.z ≠ out
  distinct : t.i = D → t.z ≠ D
  blockA : GoodZ a d s → t.i = D → t.u ≠ C → t.z ≠ A
  guardU : s.link → s.u ≠ C → t.u ≠ C
  prefer : s.z = B → t.z = C → ¬a
  guardZ : s.link → (s.z = C → ¬d) → t.z = C → ¬d

theorem propagate (a d : Prop) (s t : State) (f : LocalFacts a d s)
    (st : Step a d s t)
    (h : (s.i = C ∧ Front s) ∨ (s.i = D ∧ GoodZ a d s ∧ s.u ≠ C))
    (mon : t.i = C → s.i = C) (bad : t.i = C ∨ t.i = D) :
    (t.i = C ∧ Front t) ∨ (t.i = D ∧ GoodZ a d t ∧ t.u ≠ C) := by
  rcases bad with tc|td
  · have sc := mon tc
    have h' : Front s := h.elim And.right (fun j => by simp [sc] at j)
    have e := f.atC sc h'
    have w := st.keepX sc h' e tc
    exact .inl ⟨tc, st.keepZ sc h' e tc, w.1, w.2, st.outside h'.2.2.2⟩
  have w : s.link ∧ GoodZ a d s ∧ s.u ≠ C := by
    rcases h with ⟨sc,hc⟩|⟨sd,hz,hu⟩
    · exact ⟨f.atC sc hc, .inl hc.1, by simp [hc.2.2.2]⟩
    refine ⟨?_,hz,hu⟩
    rcases hz with zb|⟨zc,nd,na⟩
    · exact f.direct sd zb
    · exact f.viaX sd zc nd na (f.seats sd (by simp [zc]))
  have tu := st.guardU w.1 w.2.2
  refine .inr ⟨td, ?_, tu⟩
  cases e : t.z with
  | A => exact False.elim (st.blockA w.2.1 td tu e)
  | B => exact .inl e
  | C =>
    refine .inr ⟨e,st.guardZ w.1 ?_ e,?_⟩
    · rcases w.2.1 with zb|zc
      · simp [zb]
      · exact fun _ => zc.2.1
    · rcases w.2.1 with zb|zc
      · exact st.prefer zb e
      · exact zc.2.2
  | D => exact False.elim (st.distinct td e)
  | out =>
    apply False.elim
    apply st.matched _ e
    rcases w.2.1 with zb|zc
    · simp [zb]
    · simp [zc.1]

def Invariant (a d : Prop) (s : State) :=
  (s.i = C ∧ Front s) ∨ (s.i = D ∧ GoodZ a d s ∧ s.u ≠ C)

theorem noStop (a d : Prop) (s : State) (f : LocalFacts a d s)
    (h : Invariant a d s) : s.link := by
  rcases h with ⟨sc,hc⟩|⟨sd,hz,_⟩
  · exact f.atC sc hc
  rcases hz with zb|⟨zc,nd,na⟩
  · exact f.direct sd zb
  · exact f.viaX sd zc nd na (f.seats sd (by simp [zc]))

theorem obstruction (a d : Prop) (v : Nat → State) (n : Nat)
    (init : Invariant a d (v 0))
    (localFacts : ∀ t, t ≤ n → LocalFacts a d (v t))
    (steps : ∀ t, t < n → Invariant a d (v t) → Step a d (v t) (v (t+1)))
    (mon : ∀ t, t < n → (v (t+1)).i = C → (v t).i = C)
    (bad : ∀ t, t ≤ n → (v t).i = C ∨ (v t).i = D) : (v n).link := by
  have inv (k : Nat) (hk : k ≤ n) : Invariant a d (v k) := by
    induction k with
    | zero => exact init
    | succ k ih =>
      exact propagate a d _ _ (localFacts k (by omega))
        (steps k (by omega) (ih (by omega))) (ih (by omega)) (mon k (by omega)) (bad _ hk)
  exact noStop a d _ (localFacts _ (Nat.le_refl _)) (inv _ (Nat.le_refl _))

/- Conditional interface to the economic proof. No assumption that all
   hidden score orders are the displayed order. -/
structure Certificate where
  a : Prop
  d : Prop
  v : Nat → State
  n : Nat
  init : Invariant a d (v 0)
  localFacts : ∀ t, t ≤ n → LocalFacts a d (v t)
  steps : ∀ t, t < n → Invariant a d (v t) → Step a d (v t) (v (t+1))
  mon : ∀ t, t < n → (v (t+1)).i = C → (v t).i = C
  bad : ∀ t, t ≤ n → (v t).i = C ∨ (v t).i = D
  stop : ¬(v n).link

theorem emptyCertificate (h : Certificate) : False :=
  h.stop (obstruction h.a h.d h.v h.n h.init h.localFacts h.steps h.mon h.bad)

def Regret {W : Type} (f : W → Nat) : Prop :=
  (∀ w, f w ≤ 1) ∧ ∃ w, f w < 1

theorem disclosure {W U : Type} (full : W → Nat) (hidden : U → Nat)
    (cert : ∀ w, 1 < full w → Nonempty Certificate)
    (plus : ∃ w, some (full w) = finalSchool (run c R))
    (minus : ∃ u, some (hidden u) = finalSchool (run other R)) :
    Regret full ∧ ¬ Regret hidden := by
  obtain ⟨w,hw⟩ := plus
  obtain ⟨u,hu⟩ := minus
  rw [histories.2.2.1] at hw
  rw [histories.2.2.2] at hu
  have h1 : full w = 0 := Option.some.inj hw
  have h2 : hidden u = 3 := Option.some.inj hu
  refine ⟨⟨?_,w, by omega⟩, ?_⟩
  · intro y
    apply Nat.le_of_not_lt
    intro h
    obtain ⟨obj⟩ := cert y h
    exact emptyCertificate obj
  · intro h
    have := h.1 u
    omega

/- The finite alternatives plus the two paper reductions, quantified
   over arbitrary families of compatible scenarios. -/
theorem allReports {U : Type} (pay : U → Row → Nat)
    (analytic : ∀ r ∈ reports, excluded r = true → ∀ u, 1 ≤ pay u r)
    (realize : ∀ r ∈ reports, excluded r = false →
       ∃ u, some (pay u r) = finalSchool (adverse r)) :
    ∀ r ∈ reports, ¬ Regret (fun u => pay u r) := by
  intro r hr bad
  cases e : excluded r with
  | true =>
    obtain ⟨y,hy⟩ := bad.2
    exact Nat.not_lt_of_ge (analytic r hr e y) hy
  | false =>
    obtain ⟨u,hu⟩ := realize r hr e
    have h := List.all_eq_true.mp partition.2.2.2 r hr
    unfold covered at h
    rw [e, ← hu] at h
    have z : 1 < pay u r := by simpa using h
    exact Nat.not_lt_of_ge (bad.1 u) z

theorem outsideBranch :
    (sites.filter (fun s => s < 1 && threshold mu s < score s 0)) = [] ∧
    (sites.all (fun s => 0 < threshold mu s)) = true ∧
    (R.takeWhile (fun s => s != 1)) = [0] := by decide +kernel

#print axioms allReports
#print axioms outsideBranch
#print axioms emptyCertificate
#print axioms disclosure
#print axioms signal
#print axioms histories
#print axioms losses
#print axioms propagate
#print axioms noStop
#print axioms obstruction

/- Completeness is parametric: removing the first symbol leaves all
   later symbols available precisely because the row has no duplicates. -/
theorem enumComplete (n : Nat) (pool r : Row) (hn : r.length ≤ n)
    (hd : r.Nodup) (hs : r ⊆ pool) : r ∈ prefixes n pool := by
  induction n generalizing pool r with
  | zero =>
    have : r = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [this, prefixes]
  | succ n ih =>
    cases r with
    | nil => simp [prefixes]
    | cons a t =>
      obtain ⟨ha, ht⟩ := List.nodup_cons.mp hd
      have sub : t ⊆ pool.erase a := by
        intro b hb
        have hne : b ≠ a := by
          intro h
          exact ha (h ▸ hb)
        exact (List.mem_erase_of_ne hne).mpr (hs (List.mem_cons_of_mem _ hb))
      rw [prefixes]
      apply List.mem_cons_of_mem
      refine List.mem_flatMap.mpr ⟨a, hs (by simp), ?_⟩
      exact List.mem_map.mpr ⟨t, ih _ _ (by simpa using hn) ht sub, rfl⟩

def Valid (r : Row) := r.Nodup ∧ r ⊆ sites

theorem complete (r : Row) (hr : Valid r) : r ∈ reports :=
  enumComplete 4 sites r (hr.1.length_le_of_subset hr.2) hr.1 hr.2

theorem reportDomain :
    Valid R ∧ reports.Nodup ∧
    (reports.filter excluded).length = 23 ∧
    (reports.filter (fun r => !excluded r && risky.contains r)).length = 9 ∧
    (reports.filter (fun r => !excluded r && !risky.contains r)).length = 33 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Valid, R, sites, List.cons_subset]
  all_goals decide +kernel

/- Local restrictions on a deviation trajectory. The terminal award is
   encoded in the same order as the numerical histories. The trajectory
   may start after the direct exchange singled out in the DA lemma.
   No "bad path" or empty certificate is required as a field. -/
def code : Seat → Nat
  | A => 0 | B => 1 | C => 2 | D => 3 | out => 4

def Lower (s : State) := s.i = C ∨ s.i = D

structure TraceFacts (award : Nat) where
  a : Prop
  d : Prop
  v : Nat → State
  n : Nat
  score : award = code (v n).i
  placed : (v n).i ≠ out
  stopped : ¬(v n).link
  prior : ∀ t, t < n → Lower (v (t+1)) → Lower (v t)
  beforeC : ∀ t, t < n → (v (t+1)).i = C → (v t).i = C
  cycles : ∀ t, t ≤ n → Lower (v t) → LocalFacts a d (v t)
  enterC : (v 0).i = C → Front (v 0)
  enterD : (v 0).i = D → (v n).x = B → GoodZ a d (v 0) ∧ (v 0).u ≠ C
  trade : ((v n).i = C ∨ (v n).x = B) → ∀ t, t < n →
    Invariant a d (v t) → Lower (v (t+1)) → Step a d (v t) (v (t+1))

private theorem backward {P : Nat → Prop} {n : Nat} (last : P n)
    (prev : ∀ t, t < n → P (t+1) → P t) (k : Nat) (hk : k ≤ n) : P k := by
  suffices ∀ m t, t + m = n → P t from this (n-k) k (by omega)
  intro m
  induction m with
  | zero =>
    intro t ht
    have : t = n := by omega
    exact this.symm ▸ last
  | succ m ih =>
    intro t ht
    exact prev t (by omega) (ih (t+1) (by omega))

theorem reduceTrace {award : Nat} (h : TraceFacts award) (loss : 1 < award) :
    Nonempty Certificate := by
  have last : Lower (h.v h.n) := by
    rw [h.score] at loss
    have hp := h.placed
    unfold Lower
    cases e : (h.v h.n).i <;> simp_all [code]
  have back (k : Nat) (hk : k ≤ h.n) : Lower (h.v k) := by
    exact backward (P := fun t => Lower (h.v t)) last h.prior k hk
  have lf := fun k hk => h.cycles k hk (back k hk)
  have tail : (h.v h.n).i = C ∨ (h.v h.n).x = B := by
    rcases last with c0 | d0
    · exact .inl c0
    have hf := lf h.n (Nat.le_refl _)
    exact .inr (hf.seats d0 (fun z => h.stopped (hf.direct d0 z)))
  have start : Invariant h.a h.d (h.v 0) := by
    rcases back 0 (Nat.zero_le _) with hc | hd
    · exact .inl ⟨hc, h.enterC hc⟩
    have hx : (h.v h.n).x = B := by
      rcases tail with c0 | b0
      · have early (k : Nat) (hk : k ≤ h.n) : (h.v k).i = C := by
          exact backward (P := fun t => (h.v t).i = C) c0 h.beforeC k hk
        have := early 0 (Nat.zero_le _)
        simp [hd] at this
      · exact b0
    exact .inr ⟨hd, h.enterD hd hx⟩
  exact ⟨⟨h.a, h.d, h.v, h.n, start, lf,
    fun t ht inv => h.trade tail t ht inv (back _ ht),
    h.beforeC, back, h.stopped⟩⟩

#print axioms reduceTrace

/- One scenario space, restricted by a disclosure event. The realizations
   and conversion of a purported loss are inputs, not computations over
   all real priorities. -/
theorem comparison {U : Type} (pay : U → Row → Nat) (revealed : U → Prop)
    (analytic : ∀ r ∈ reports, excluded r = true → ∀ u, 1 ≤ pay u r)
    (realize : ∀ r ∈ reports, excluded r = false →
       ∃ u, some (pay u r) = finalSchool (adverse r))
    (plus : ∃ u, revealed u ∧ some (pay u R) = finalSchool (run c R))
    (trace : ∀ u, revealed u → TraceFacts (pay u R)) :
    (∀ r, Valid r → ¬Regret (fun u => pay u r)) ∧
    Valid R ∧ Regret (fun u : {u // revealed u} => pay u.val R) ∧
    (∃ u, ¬revealed u ∧ pay u R = 3) := by
  have hR := reportDomain.1
  have minus : ∃ u, some (pay u R) = finalSchool (run other R) := by
    have h := realize R (complete R hR) (by decide +kernel)
    have e : adverse R = run other R := by rfl
    rwa [e] at h
  obtain ⟨w,hw,hg⟩ := plus
  have h := disclosure (fun u : {u // revealed u} => pay u.val R)
    (fun u => pay u R) (fun u => reduceTrace (trace u.val u.property)) ⟨⟨w,hw⟩,hg⟩ minus
  refine ⟨fun r hr => allReports pay analytic realize r (complete r hr), hR, h.1, ?_⟩
  obtain ⟨u,hu⟩ := minus
  rw [histories.2.2.2] at hu
  have d : pay u R = 3 := Option.some.inj hu
  refine ⟨u, fun e => ?_, d⟩
  have bad : pay u R ≤ 1 := h.1.1 ⟨u,e⟩
  omega

#print axioms enumComplete
#print axioms complete
#print axioms reportDomain
#print axioms comparison
/- Strengthen the interface to the two concrete undisclosed worlds.
   The only analytic assumptions are IR at A, preservation of B on BCD,
   and survival of a gain when the missing D is appended to a BC tail. -/
theorem appendTable : reports.all (fun r =>
    !(r.contains 0 && r.erase 0 == [1,2]) ||
    (reports.contains (r ++ [3]) && (r ++ [3]).erase 0 == [1,2,3])) = true := by
  decide +kernel

theorem twoWorlds {U : Type} (pay : U → Row → Nat) (revealed : U → Prop)
    (chain flatWorld win : U)
    (chainPay : ∀ r ∈ risky, some (pay chain r) = finalSchool (run other r))
    (flatPay : ∀ r ∈ reports, excluded r = false → r ∉ risky →
      some (pay flatWorld r) = finalSchool (flat r))
    (ir : ∀ r ∈ reports, ∀ u, pay u r = 0 → 0 ∈ r)
    (lower : ∀ r ∈ reports, r.erase 0 = [1,2,3] → ∀ u, pay u r = 1)
    (appendD : ∀ r ∈ reports, r.erase 0 = [1,2] → ∀ u,
      pay u r = 0 → pay u (r ++ [3]) = 0)
    (isWin : revealed win)
    (winPay : some (pay win R) = finalSchool (run c R))
    (trace : ∀ u, revealed u → TraceFacts (pay u R)) :
    (∀ r, Valid r → ¬Regret (fun u => pay u r)) ∧
    Valid R ∧ Regret (fun u : {u // revealed u} => pay u.val R) ∧
    (∃ u, ¬revealed u ∧ pay u R = 3) := by
  refine comparison pay revealed ?_ ?_ ⟨win,isWin,winPay⟩ trace
  · intro r hr e u
    apply Nat.le_of_not_lt
    intro hz
    have z : pay u r = 0 := by omega
    have ha := ir r hr u z
    simp [excluded, ha] at e
    rcases e with bc | bcd
    · have h := List.all_eq_true.mp appendTable r hr
      simp [ha, bc] at h
      have g := appendD r hr bc u z
      have d := lower _ h.1 h.2 u
      omega
    · have d := lower r hr bcd u
      omega
  · intro r hr he
    by_cases m : r ∈ risky
    · exact ⟨chain, by simpa [adverse, m] using chainPay r m⟩
    · exact ⟨flatWorld, by simpa [adverse, m] using flatPay r hr he m⟩

#print axioms appendTable
#print axioms twoWorlds

/- The same priority matrix and reports of the five other students are
   built into run; changing b alone flips the sign of the deviation. -/
theorem flipOne :
    ids.filter (fun a => c.contains a != other.contains a) = [1] ∧
    run c P = run other P ∧ finalSchool (run c P) = some 1 ∧
    finalSchool (run c R) = some 0 ∧ finalSchool (run other R) = some 3 := by
  rw [histories.1, histories.2.1, histories.2.2.1, histories.2.2.2]
  decide +kernel

/- An arbitrary first TP exchange. "above s a b" compares priorities;
   "want a s" is demand before the exchange, "later" after it.
   No discreteness or bound on scores is used. -/
section First
variable {I S : Type}
def Eligible (above : S → I → I → Prop) (yes : I → Prop)
    (want : I → S → Prop) (a : I) (s : S) :=
  want a s ∧ ∀ b, want b s → above s b a → yes b

theorem firstBlock (above : S → I → I → Prop)
    (yes temp : I → Prop) (want later : I → S → Prop) (old new : I → S)
    (trans : ∀ s a b d, above s a b → above s b d → above s a d)
    (stable : ∀ a b, want a (old b) → ¬above (old b) a b)
    (shrinks : ∀ a s, later a s → want a s)
    (selected : ∀ b, new b ≠ old b →
      Eligible above yes want b (new b) ∧
      ∀ a, temp a → Eligible above yes want a (new b) → ¬above (new b) a b)
    (block : ∃ a b, later a (new b) ∧ above (new b) a b) :
    ∃ a, yes a ∧ ¬temp a := by
  obtain ⟨a,b,hd,hp⟩ := block
  have wa := shrinks a _ hd
  have moved : new b ≠ old b := by
    intro e
    rw [e] at wa hp
    exact stable a b wa hp
  obtain ⟨eligible,top⟩ := selected b moved
  refine ⟨a, eligible.2 a wa hp, fun h => top a h ⟨wa, ?_⟩ hp⟩
  intro d wd higher
  exact eligible.2 d wd (trans _ _ _ _ higher hp)
end First

/- A permanent agent stays at her initial school. If that school is
   initially temporary (codes B or C), this is impossible. -/
theorem identifyJ (temp : Nat → Prop) (initial : Nat → Nat)
    (permanent : ∃ a, a ∈ c ∧ ¬temp a)
    (fixed : ∀ a ∈ c, ¬temp a → initial a = get mu a)
    (traded : ∀ a ∈ c, initial a = 1 ∨ initial a = 2 → temp a) :
    ¬temp 4 ∧ initial 4 = 0 := by
  obtain ⟨a,ha,hp⟩ := permanent
  have h := fixed a ha hp
  have notBC := fun hb => hp (traded a ha hb)
  simp [c] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact False.elim (notBC (.inl h))
  · exact False.elim (notBC (.inl h))
  · exact False.elim (notBC (.inr h))
  · exact ⟨hp,h⟩

#print axioms flipOne
#print axioms firstBlock
#print axioms identifyJ
/- Lift only b at C and D to 13/14. Check the full score range and
   induced order, not just the minimum at the observed assignment. -/
def raised : Table := [[4,5,2,0,1,3],[2,3,4,0,1,5],[1,0,2,5,4,3],[1,0,2,3,4,5]]
def mark (s a : Nat) := if a == 1 && s >= 2 then 13 else 2 * score s a
def soundRow (s : Nat) : Bool :=
  let row := line raised s
  row.length == 6 && ids.all fun a =>
    row.contains a && 0 < mark s a && mark s a < 14 &&
    ids.all fun b => (decide (row.idxOf a < row.idxOf b) == decide (mark s b < mark s a))
def newLine (s : Nat) :=
  let w := pool raised mu s
  if w.length == q s then mark s (w.getLast?.getD 6) else 0

theorem lifted : sites.all soundRow = true ∧
    sites.map (fun s => mark s 0) = [6,6,12,12] ∧
    sites.map newLine = [12,4,10,6] ∧
    play raised c P = some base ∧ play raised c R = some base := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

#print axioms lifted
end Disclosure
