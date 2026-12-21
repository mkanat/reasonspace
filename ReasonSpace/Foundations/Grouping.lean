module

public import ReasonSpace.Foundations.Shares
public import Mathlib.Data.Multiset.AddSub

@[expose] public section

/-! §13. Any grouping operation gives descriptions with equal shares the same effect. -/
noncomputable section

namespace ReasonSpace
variable {P E : Type*}

namespace Grouping
variable (g : Grouping E) (p : P → E)

/-- A tree of uniform depth, indexed by its leaves and its effect. -/
inductive Perfect : ℕ → Multiset P → E → Prop where
  /-- A single leaf carries the effect of its label. -/
  | leaf (x : P) : Perfect 0 {x} (p x)
  /-- Two trees of equal depth joined by `g.j`. -/
  | pair {n A B a b} : Perfect n A a → Perfect n B b → Perfect (n+1) (A+B) (g.j a b)

variable {g p} {n : ℕ} {A B C D : Multiset P} {a b c d : E}

/-- A perfect tree of depth `n` has `2^n` leaves. -/
theorem Perfect.card (h : g.Perfect p n A a) : A.card = 2^n := by
  induction h with
  | leaf => simp
  | pair _ _ u v => rw [Multiset.card_add,u,v,pow_succ,mul_two]

/-- A perfect tree with leaf `x` splits into two halves of one less depth, with `x` in the first. -/
theorem Perfect.pull {x : P} (h : g.Perfect p (n+1) (x ::ₘ A) a) :
    ∃ U V u v, A = U+V ∧ a = g.j u v ∧ g.Perfect p n (x ::ₘ U) u ∧ g.Perfect p n V v := by
  generalize e : x ::ₘ A = M at h
  cases h with
  | @pair _ L R l r hl hr =>
    have h : x ∈ L+R := e ▸ Multiset.mem_cons_self x A
    rcases Multiset.mem_add.mp h with k|k
    · obtain ⟨U,rfl⟩ := Multiset.exists_cons_of_mem k
      rw [Multiset.cons_add] at e
      exact ⟨U,R,l,r,(Multiset.cons_inj_right x).mp e,rfl,hl,hr⟩
    · obtain ⟨U,rfl⟩ := Multiset.exists_cons_of_mem k
      rw [add_comm,Multiset.cons_add] at e
      exact ⟨U,L,r,l,(Multiset.cons_inj_right x).mp e,g.comm ..,hr,hl⟩

/-- Exchange one leaf from each half while preserving the joint effect. -/
theorem Perfect.exchange {x y : P} (h : g.Perfect p n (x ::ₘ A) a) (k : g.Perfect p n (y ::ₘ B) b) :
    ∃ u v, g.Perfect p n (y ::ₘ A) u ∧ g.Perfect p n (x ::ₘ B) v ∧ g.j a b = g.j u v := by
  induction n generalizing A B a b with
  | zero =>
    have aux {z : P} {M : Multiset P} {t : E} (f : g.Perfect p 0 (z ::ₘ M) t) :
        M = 0 ∧ t = p z := by
      generalize e : z ::ₘ M = N at f
      cases f with
      | leaf i =>
        have eq : z = i := Multiset.mem_singleton.mp (e ▸ Multiset.mem_cons_self z M)
        subst i
        exact ⟨(Multiset.cons_inj_right z).mp e,rfl⟩
    obtain ⟨rfl,rfl⟩ := aux h
    obtain ⟨rfl,rfl⟩ := aux k
    exact ⟨_,_,.leaf _,.leaf _,g.comm ..⟩
  | succ n ih =>
    obtain ⟨U,V,u,v,rfl,rfl,l,r⟩ := h.pull
    obtain ⟨W,Z,w,z,rfl,rfl,s,t⟩ := k.pull
    obtain ⟨i,j,a,b,e⟩ := ih l s
    rw [← Multiset.cons_add,← Multiset.cons_add]
    exact ⟨_,_,.pair a r,.pair b t,by rw [g.medial,e,g.medial i j]⟩

/-- Move the target leaves into the first half, one at a time. -/
theorem Perfect.partition (h : g.Perfect p n A a) (k : g.Perfect p n B b)
    (eq : A+B = C+D) (card : A.card = C.card) :
    ∃ u v, g.Perfect p n C u ∧ g.Perfect p n D v ∧ g.j a b = g.j u v := by
  suffices ∀ (T S R : Multiset P) (a b : E) (B : Multiset P),
      g.Perfect p n (S+R) a → g.Perfect p n B b → R+B = T+D → R.card = T.card →
      ∃ u v, g.Perfect p n (S+T) u ∧ g.Perfect p n D v ∧ g.j a b = g.j u v by
    simpa using this C 0 A a b B (by simpa) k eq card
  intro T
  induction T using Multiset.induction_on with
  | empty =>
    intro S R a b B h k e c
    have er := Multiset.card_eq_zero.mp c
    subst R
    rw [zero_add,zero_add] at e
    exact ⟨a,b,h,e ▸ k,rfl⟩
  | cons x T ih =>
    intro S R a b B h k e c
    have hx : x ∈ R+B := by rw [e,Multiset.cons_add];simp
    by_cases inR : x ∈ R
    · obtain ⟨U,rfl⟩ := Multiset.exists_cons_of_mem inR
      rw [Multiset.cons_add,Multiset.cons_add,Multiset.cons_inj_right] at e
      rw [Multiset.card_cons,Multiset.card_cons] at c
      rw [Multiset.add_cons,← Multiset.cons_add] at h ⊢
      exact ih _ _ a b B h k e (Nat.succ.inj c)
    obtain ⟨W,rfl⟩ := Multiset.exists_cons_of_mem ((Multiset.mem_add.mp hx).resolve_left inR)
    obtain ⟨y,hy⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < R.card by rw [c];simp)
    obtain ⟨U,rfl⟩ := Multiset.exists_cons_of_mem hy
    rw [Multiset.add_cons] at h
    obtain ⟨u,v,hu,hv,he⟩ := h.exchange k
    rw [Multiset.add_cons,Multiset.cons_add x,Multiset.cons_inj_right,
      Multiset.cons_add,← Multiset.add_cons] at e
    rw [Multiset.card_cons,Multiset.card_cons] at c
    rw [← Multiset.cons_add] at hu
    rw [Multiset.add_cons,← Multiset.cons_add,he]
    exact ih _ _ u v _ hu hv e (Nat.succ.inj c)

/-- Perfect trees with the same leaves have the same effect. -/
theorem Perfect.unique (h : g.Perfect p n A a) (k : g.Perfect p n A b) : a = b := by
  induction h generalizing b with
  | leaf x =>
    generalize e : ({x} : Multiset P) = M at k
    cases k with
    | leaf y => rw [Multiset.singleton_inj.mp e]
  | @pair n L R l r hl hr il ir =>
    generalize e : L + R = M at k
    cases k with
    | @pair _ C D c d hc hd =>
      obtain ⟨u,v,hu,hv,he⟩ := hc.partition hd e.symm (hc.card.trans hl.card.symm)
      rw [he,il hu,ir hv]

variable (g p)

/-- Every description evaluates to the effect of a perfect tree of any
sufficiently large depth, whose leaves count the description's shares. -/
theorem expand [DecidableEq P] (t : Term P) :
    ∃ k : ℕ, ∀ n ≥ k, ∃ M : Multiset P, g.Perfect p n M (t.eval g.j p) ∧
      ∀ i, (M.count i : ℝ) = 2^n * weights t i := by
  induction t with
  | point a =>
    refine ⟨0,fun n _ => ?_⟩
    induction n with
    | zero =>
      refine ⟨_,.leaf a,fun i => ?_⟩
      by_cases h : i = a
      · subst i;simp [weights,Term.eval]
      · simp [weights,Term.eval,h,Ne.symm h]
    | succ n ih =>
      obtain ⟨M,h,k⟩ := ih (Nat.zero_le _)
      have d := h.pair h
      rw [g.idem] at d
      exact ⟨_,d,fun i => by rw [Multiset.count_add,Nat.cast_add,k,pow_succ];ring⟩
  | joint a b ha hb =>
    obtain ⟨i,h⟩ := ha
    obtain ⟨j,k⟩ := hb
    refine ⟨max i j+1,?_⟩
    rintro (_|n) hn
    · omega
    obtain ⟨M,u,v⟩ := h n (by omega)
    obtain ⟨N,r,s⟩ := k n (by omega)
    refine ⟨_,u.pair r,fun l => ?_⟩
    rw [Multiset.count_add,Nat.cast_add,v,s,fork,pow_succ,Pi.smul_apply,
      Pi.add_apply,smul_eq_mul];ring

/-- §13. Equal contributions imply equal evaluations. Overlaps and different depths are allowed. -/
theorem lists (a b : Term P) (h : weights a = weights b) :
    a.eval g.j p = b.eval g.j p := by
  classical
  obtain ⟨i,u⟩ := g.expand p a
  obtain ⟨j,v⟩ := g.expand p b
  obtain ⟨M,r,s⟩ := u (i+j) (by omega)
  obtain ⟨N,t,w⟩ := v (i+j) (by omega)
  have e : M = N := by
    apply Multiset.ext.mpr
    intro x
    exact Nat.cast_injective (R := ℝ) (by rw [s,w,h])
  subst N
  exact r.unique t

end Grouping
end ReasonSpace
