import GWMemoir.P1NCFPatch
import GWMemoir.P1NCBOp

/-!
# Regularizing operators patched from two models: the remainders

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118) and Proposition 1.1.10 of the book, in the form used for the operator along the nodal
centre of a ghost-bubble chart: an sc-operator `T : E → F` and two regularizing models
`T_i : E_i → F_i` with sc-operators `R_i : E → E_i`, `Q_i : F → F_i`.  The **remainder** of the
model `i` is

  `C_i = T_i R_i − Q_i T : E → F_i`.

In `GWMemoir.p1ncf_regularizing_patch` the remainders are sc⁺-operators `K_i`.  Here:

* `p1ncrSub`: the difference of two sc-operators;
* `P1NCRRaise C`: `C` raises the level by one on the base level, `x ∈ E_m ⇒ C x ∈ F_{m+1}`;
  `p1ncr_raise_iff`: equivalently `C_m(E_m) ⊆ F_{m+1}` on every level;
* **`p1ncrPlus`**: an sc-operator with `P1NCRRaise` is an sc⁺-operator (the level maps
  `E_m → F_{m+1}` are continuous by the closed graph theorem), `p1ncrPlus_toScOperator`;
* **`p1ncr_regularizing_patch_raise`**: `p1ncf_regularizing_patch` with the remainders in place of
  `K_i`;
* `P1NCRLoc T M`: the local statement `e ∈ E_m`, `T e ∈ F_{m+1}` ⇒ `M e ∈ (F_i)_{m+1}` for a
  model `M = T_i R_i`; `p1ncr_loc_of_raise`, `p1ncr_loc_of_regularizing`;
* **`p1ncr_regularizing_amb_loc`**, **`p1ncr_regularizing_amb`**: the same when `S_i` take
  values in a space `Ē` containing `E` (`ι : E → Ē` with `ι x ∈ Ē_m ⇒ x ∈ E_m`) and
  `S₁ R₁ + S₂ R₂ = ι`, from the local statements or from level-raising remainders: this allows
  `S_i` which do not respect the linear constraints of `E`;
* `p1ncr_reflect_ofSubspace`, `p1ncr_regularizing_incl`: the inclusion of an sc-subspace
  reflects the levels, and a regularizing operator stays regularizing when its values are
  read in an sc-space containing its target as an sc-subspace;
* `p1ncr_raise_zero`, `p1ncr_raise_scPlus`, `p1ncr_raise_add`: the property holds for `0`, for
  sc⁺-operators and for sums.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

variable {E F : ScBanach}

/-! ## 1. Differences and the level-raising property -/

/-- The difference `S − T` of two sc-operators. -/
def p1ncrSub (S T : ScOperator E F) : ScOperator E F where
  lvl m := S m - T m
  incl_comm m x := by
    simp only [_root_.sub_apply, map_sub, S.incl_comm, T.incl_comm]

@[simp] lemma p1ncrSub_apply (S T : ScOperator E F) (m : ℕ) (x : E m) :
    p1ncrSub S T m x = S m x - T m x := rfl

/-- **`C` raises the level by one**: `x ∈ E_m ⇒ C x ∈ F_{m+1}`, on the base level. -/
def P1NCRRaise (C : ScOperator E F) : Prop :=
  ∀ (m : ℕ) (x : E 0), x ∈ range (E.toBase m) → C 0 x ∈ range (F.toBase (m + 1))

/-- `P1NCRRaise C` on the levels: `C_m(E_m) ⊆ F_{m+1}`. -/
theorem p1ncr_raise_iff (C : ScOperator E F) :
    P1NCRRaise C ↔ ∀ (m : ℕ) (x : E m), C m x ∈ range (F.incl m) := by
  constructor
  · intro h m x
    obtain ⟨z, hz⟩ := h m (E.toBase m x) ⟨x, rfl⟩
    refine ⟨z, F.toBase_injective m ?_⟩
    rw [C.toBase_comm, ← hz]
    rfl
  · rintro h m _ ⟨x, rfl⟩
    obtain ⟨z, hz⟩ := h m x
    refine ⟨z, ?_⟩
    rw [← C.toBase_comm, ← hz]
    rfl

lemma p1ncr_raise_zero : P1NCRRaise (p1ncrSub (ScOperator.id E) (ScOperator.id E)) := by
  intro m x _
  refine ⟨0, ?_⟩
  rw [map_zero]
  exact (sub_self x).symm

/-- An sc⁺-operator raises the level. -/
lemma p1ncr_raise_scPlus (K : ScPlus E F) : P1NCRRaise K.toScOperator := fun _ _ hx =>
  K.toScOperator_mem_range_toBase_succ hx

lemma p1ncr_raise_add {C C' : ScOperator E F} (h : P1NCRRaise C) (h' : P1NCRRaise C') :
    P1NCRRaise (C + C') := fun m x hx =>
  p1ncf_mem_add (h m x hx) (h' m x hx)

/-! ## 2. Level-raising sc-operators are sc⁺ -/

section Plus

variable (C : ScOperator E F) (hC : P1NCRRaise C)

/-- The value in `F_{m+1}` of a level-raising sc-operator at a point of `E_m`. -/
def p1ncrVal (m : ℕ) (x : E m) : F (m + 1) := ((p1ncr_raise_iff C).1 hC m x).choose

lemma p1ncrVal_spec (m : ℕ) (x : E m) : F.incl m (p1ncrVal C hC m x) = C m x :=
  ((p1ncr_raise_iff C).1 hC m x).choose_spec

/-- The level map `E_m → F_{m+1}` of a level-raising sc-operator, as a linear map. -/
def p1ncrLin (m : ℕ) : E m →ₗ[ℝ] F (m + 1) where
  toFun := p1ncrVal C hC m
  map_add' x y := by
    apply F.incl_injective m
    rw [map_add, p1ncrVal_spec, p1ncrVal_spec, p1ncrVal_spec, map_add]
  map_smul' c x := by
    apply F.incl_injective m
    rw [map_smul, p1ncrVal_spec, p1ncrVal_spec, map_smul]
    rfl

lemma p1ncrLin_spec (m : ℕ) (x : E m) : F.incl m (p1ncrLin C hC m x) = C m x :=
  p1ncrVal_spec C hC m x

lemma p1ncrLin_continuous (m : ℕ) : Continuous (p1ncrLin C hC m) := by
  refine (p1ncrLin C hC m).continuous_of_seq_closed_graph fun u x y hu hy => ?_
  apply F.incl_injective m
  have h1 : Tendsto (fun n => F.incl m ((p1ncrLin C hC m ∘ u) n)) atTop (𝓝 (F.incl m y)) :=
    ((F.incl m).continuous.tendsto y).comp hy
  have h2 : Tendsto (fun n => F.incl m ((p1ncrLin C hC m ∘ u) n)) atTop (𝓝 (C m x)) := by
    have := ((C m).continuous.tendsto x).comp hu
    refine this.congr fun n => ?_
    exact (p1ncrLin_spec C hC m (u n)).symm
  rw [tendsto_nhds_unique h1 h2, p1ncrLin_spec]

/-- **A level-raising sc-operator is an sc⁺-operator** (closed graph theorem). -/
def p1ncrPlus : ScPlus E F where
  lvl m := ⟨p1ncrLin C hC m, p1ncrLin_continuous C hC m⟩
  incl_comm m x := by
    apply F.incl_injective m
    change F.incl m (F.incl (m + 1) (p1ncrLin C hC (m + 1) x)) =
      F.incl m (p1ncrLin C hC m (E.incl m x))
    rw [p1ncrLin_spec, p1ncrLin_spec, C.incl_comm]

@[simp] lemma p1ncrPlus_toScOperator (m : ℕ) (x : E m) :
    (p1ncrPlus C hC).toScOperator m x = C m x :=
  p1ncrLin_spec C hC m x

end Plus

/-! ## 3. Patching with the remainders -/

variable {E₁ F₁ E₂ F₂ : ScBanach}

/-- **Patching regularizing sc-operators, with the remainders**: if `S₁ R₁ + S₂ R₂ = 1`, `T₁`,
`T₂` are regularizing and the remainders `T_i R_i − Q_i T` raise the level, then `T` is
regularizing (`GWMemoir.p1ncf_regularizing_patch` with `K_i = p1ncrPlus (T_i R_i − Q_i T)`). -/
theorem p1ncr_regularizing_patch_raise {T : ScOperator E F} {T₁ : ScOperator E₁ F₁}
    {T₂ : ScOperator E₂ F₂} (h₁ : T₁.IsRegularizing) (h₂ : T₂.IsRegularizing)
    (R₁ : ScOperator E E₁) (R₂ : ScOperator E E₂) (S₁ : ScOperator E₁ E) (S₂ : ScOperator E₂ E)
    (Q₁ : ScOperator F F₁) (Q₂ : ScOperator F F₂)
    (hS : ∀ x : E 0, S₁ 0 (R₁ 0 x) + S₂ 0 (R₂ 0 x) = x)
    (hC₁ : P1NCRRaise (p1ncrSub (T₁.comp R₁) (Q₁.comp T)))
    (hC₂ : P1NCRRaise (p1ncrSub (T₂.comp R₂) (Q₂.comp T))) :
    T.IsRegularizing :=
  p1ncf_regularizing_patch h₁ h₂ R₁ R₂ S₁ S₂ Q₁ Q₂ (p1ncrPlus _ hC₁) (p1ncrPlus _ hC₂) hS
    (fun x => by
      rw [p1ncrPlus_toScOperator, p1ncrSub_apply, ScOperator.comp_apply,
        ScOperator.comp_apply, add_sub_cancel])
    (fun x => by
      rw [p1ncrPlus_toScOperator, p1ncrSub_apply, ScOperator.comp_apply,
        ScOperator.comp_apply, add_sub_cancel])

/-- **The local statement for a model**: for `e ∈ E_m` with `T e ∈ F_{m+1}`, the model
`M = T_i R_i` has `M e ∈ (F_i)_{m+1}`. -/
def P1NCRLoc {F' : ScBanach} (T : ScOperator E F) (M : ScOperator E F') : Prop :=
  ∀ (m : ℕ) (e : E 0), e ∈ range (E.toBase m) → T 0 e ∈ range (F.toBase (m + 1)) →
    M 0 e ∈ range (F'.toBase (m + 1))

/-- A level-raising remainder gives the local statement. -/
lemma p1ncr_loc_of_raise {E' F' : ScBanach} {T : ScOperator E F} {M : ScOperator E' F'}
    {R : ScOperator E E'} {Q : ScOperator F F'} (h : P1NCRRaise (p1ncrSub (M.comp R) (Q.comp T))) :
    P1NCRLoc T (M.comp R) := fun m e hem he => by
  have h' := p1ncf_mem_add (p1ncf_mem_op Q he) (h m e hem)
  rwa [p1ncrSub_apply, ScOperator.comp_apply, ScOperator.comp_apply, add_sub_cancel] at h'

/-- For a regularizing `T` the local statement holds for every model. -/
lemma p1ncr_loc_of_regularizing {F' : ScBanach} {T : ScOperator E F} (hT : T.IsRegularizing)
    (M : ScOperator E F') : P1NCRLoc T M := fun m e _ he =>
  p1ncf_mem_op M (hT (m + 1) e he)

/-- **Patching regularizing sc-operators in an ambient space, from the local statements**: let
`ι : E → Ē` reflect the levels (`ι x ∈ Ē_m ⇒ x ∈ E_m`) and `S_i : E_i → Ē` with
`S₁ R₁ + S₂ R₂ = ι`.  If `T₁`, `T₂` are regularizing and the local statements hold for
`T₁ R₁` and `T₂ R₂`, then `T` is regularizing. -/
theorem p1ncr_regularizing_amb_loc {Eb : ScBanach} {T : ScOperator E F} {T₁ : ScOperator E₁ F₁}
    {T₂ : ScOperator E₂ F₂} (h₁ : T₁.IsRegularizing) (h₂ : T₂.IsRegularizing)
    (ι : ScOperator E Eb)
    (hι : ∀ (m : ℕ) (x : E 0), ι 0 x ∈ range (Eb.toBase m) → x ∈ range (E.toBase m))
    (R₁ : ScOperator E E₁) (R₂ : ScOperator E E₂) (S₁ : ScOperator E₁ Eb)
    (S₂ : ScOperator E₂ Eb) (hS : ∀ x : E 0, S₁ 0 (R₁ 0 x) + S₂ 0 (R₂ 0 x) = ι 0 x)
    (hL₁ : P1NCRLoc T (T₁.comp R₁)) (hL₂ : P1NCRLoc T (T₂.comp R₂)) :
    T.IsRegularizing := by
  intro m
  induction m with
  | zero => intro e _; exact ⟨e, rfl⟩
  | succ m ih =>
    intro e he
    have hem : e ∈ range (E.toBase m) := ih e (F.range_toBase_succ_le m he)
    obtain ⟨y₁, hy₁⟩ := h₁ (m + 1) _ (hL₁ m e hem he)
    obtain ⟨y₂, hy₂⟩ := h₂ (m + 1) _ (hL₂ m e hem he)
    refine hι (m + 1) e ⟨S₁ (m + 1) y₁ + S₂ (m + 1) y₂, ?_⟩
    rw [map_add, S₁.toBase_comm, S₂.toBase_comm, hy₁, hy₂]
    exact hS e

/-- **Patching regularizing sc-operators in an ambient space**: as
`p1ncr_regularizing_amb_loc`, with level-raising remainders `T_i R_i − Q_i T`. -/
theorem p1ncr_regularizing_amb {Eb : ScBanach} {T : ScOperator E F} {T₁ : ScOperator E₁ F₁}
    {T₂ : ScOperator E₂ F₂} (h₁ : T₁.IsRegularizing) (h₂ : T₂.IsRegularizing)
    (ι : ScOperator E Eb)
    (hι : ∀ (m : ℕ) (x : E 0), ι 0 x ∈ range (Eb.toBase m) → x ∈ range (E.toBase m))
    (R₁ : ScOperator E E₁) (R₂ : ScOperator E E₂) (S₁ : ScOperator E₁ Eb)
    (S₂ : ScOperator E₂ Eb) (Q₁ : ScOperator F F₁) (Q₂ : ScOperator F F₂)
    (hS : ∀ x : E 0, S₁ 0 (R₁ 0 x) + S₂ 0 (R₂ 0 x) = ι 0 x)
    (hC₁ : P1NCRRaise (p1ncrSub (T₁.comp R₁) (Q₁.comp T)))
    (hC₂ : P1NCRRaise (p1ncrSub (T₂.comp R₂) (Q₂.comp T))) :
    T.IsRegularizing :=
  p1ncr_regularizing_amb_loc h₁ h₂ ι hι R₁ R₂ S₁ S₂ hS (p1ncr_loc_of_raise hC₁)
    (p1ncr_loc_of_raise hC₂)

/-! ## 4. Sc-subspaces -/

/-- The inclusion of an sc-subspace reflects the levels. -/
lemma p1ncr_reflect_ofSubspace {Eb : ScBanach} {B : Submodule ℝ (Eb 0)} (hB : Eb.IsScSubspace B)
    (m : ℕ) (x : (Eb.ofSubspace hB) 0) (hx : p1ncbIncl hB 0 x ∈ range (Eb.toBase m)) :
    x ∈ range ((Eb.ofSubspace hB).toBase m) :=
  (mem_range_toBase_ofSubspace Eb hB m x).2 hx

/-- **A regularizing operator stays regularizing when its values are read in an sc-space
containing its target as an sc-subspace.** -/
lemma p1ncr_regularizing_incl {Fb : ScBanach} {B : Submodule ℝ (Fb 0)} (hB : Fb.IsScSubspace B)
    {T : ScOperator E (Fb.ofSubspace hB)} (hT : T.IsRegularizing) :
    ((p1ncbIncl hB).comp T).IsRegularizing := fun m e he =>
  hT m e ((mem_range_toBase_ofSubspace Fb hB m _).2 he)

end GWMemoir
