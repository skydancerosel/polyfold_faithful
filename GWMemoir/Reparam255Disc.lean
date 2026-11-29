import GWMemoir.Reparam255DiscSpace

/-!
# Theorem 2.55 on the closed unit disc

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.55, p. 56.

**Statement in the memoir.**  Let `D` be the closed unit disc, `V ⊂ ℝ^N` open, and `v ↦ φ_v` a
smooth family of diffeomorphisms of `D` with compact supports in the interior of `D`.  With
`E_m = H^{3+m}(D, ℝⁿ)`, the map `Φ : V ⊕ E → E`, `Φ(v, u) = u ∘ φ_v`, is sc-smooth.  (The memoir
writes the target of the maps as `ℝ^m`; we read it as `ℝⁿ` for a given `n`, since `m` is the
level.)

**The setting of the formalization.**
* `E_m = H^{ℓ+m}(D, ℝⁿ)` is `rpD_HDn ℓ δ n` of `GWMemoir.Reparam255DiscSpace`: `n` copies of the
  restriction of `H^{ℓ+m,δ_m}(ℝ × S¹)` to the image `ι(D)` of the disc under the affine
  chart `ι(x) = (x₁/4, 1/2 + x₂/4)` (for `ℓ = 3` the memoir's scale).
* The hypotheses (`rpD_DiscFamily`): `V` open in a finite-dimensional `W`; `(v, x) ↦ φ(v, x)`
  jointly smooth on `W × ℝ²`; for `v ∈ V`, `φ_v` has a smooth two-sided inverse; and
  `φ_v = id` outside a compact `K₀ ⊂ int D` that does not depend on `v`.  A diffeomorphism of `D`
  with compact support in `int D` is the same as such a map restricted to `D` (extend by the
  identity).  The uniform `K₀` is how we read "compact supports" for a family, as for the
  cylinder version `GWMemoir.Reparam255.memoir_theorem_2_55`.

**Proof.**  In the chart, `ψ_v = ι ∘ φ_v ∘ ι⁻¹` is a family of diffeomorphisms of `ℝ²` with
`ψ_v = id` outside the compact `ι(K₀)` of the open strip (`rpD_toReparam`).  The cylinder theorem
gives the family `T(v) = 1 - a · (·) + a · (· ∘ ψ_v)` (a cut-off `a = 1` on `ι(K₀)`) in the class
`IsScFam n` for every `n`, with `T(v) u = u ∘ ψ_v` a.e.  Write `u ∘ φ_v = u + (u ∘ φ_v - u)`: the
second term is supported in `K₀`, and `T(v)` is exactly this decomposition in the chart.  Since
`ψ_v` maps `ι(D)` onto itself and preimages of null sets under a diffeomorphism are null, `T(v)`
preserves the maps vanishing on `ι(D)` (`rpD_T_pres`), so it descends to the quotient
(`rpD_descOp`); `IsScFam.descend` passes the class to the quotient, and `IsScFam.isSck` gives
sc^n of `(v, u) ↦ T(v) u` on `V ⊕ H^{ℓ+m}(D)`.  `ℝⁿ`-valued maps are handled componentwise
(`rpD_isScFam_diag`).

## Main results

* **`memoir_theorem_2_55_disc`**: `Φ` is sc-smooth on `V ⊕ H^{ℓ+m}(D, ℝⁿ)`, and for a
  representative `u` of a class, `Φ(v, [u]) = [w]` with `w(ι x) = u(ι(φ_v x))` for a.e. `x ∈ D`.
* `rpD_rotFamily`: a witness, rotations of `D` about `0` by the angle `v χ(|x|²)`, `χ` a cut-off
  vanishing for `|x|² ≥ 1/4`; `φ_π` is not the identity (`rpD_rot_ne_id`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (δ_nonneg Zs famMap famDom IsScFam FamC isScFam_const)
open GWMemoir.Reparam255

noncomputable section

namespace GWMemoir.Reparam255Disc

/-! ## 1. Descent of an sc-operator to a quotient, and diagonal operators -/

section Ops

/-- An sc-operator `T : E → E` preserving `A_m` on every level induces `E/A → E/A`. -/
def rpD_descOp {E : ScBanach} {A : Submodule ℝ (E 0)} (hA : IsClosed (A : Set (E 0)))
    (T : ScOperator E E) (h : ∀ m (u : E m), u ∈ E.levelSub A m → T m u ∈ E.levelSub A m) :
    ScOperator (E.quotient hA) (E.quotient hA) where
  lvl m := (E.levelSub A m).liftQL ((E.levelSub A m).mkQL.comp (T m)) fun u hu =>
    (Submodule.Quotient.mk_eq_zero _).2 (h m u hu)
  incl_comm m x := by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    exact congrArg (Submodule.Quotient.mk (p := E.levelSub A m)) (T.incl_comm m x)

lemma rpD_descOp_mk {E : ScBanach} {A : Submodule ℝ (E 0)} (hA : IsClosed (A : Set (E 0)))
    (T : ScOperator E E) (h : ∀ m (u : E m), u ∈ E.levelSub A m → T m u ∈ E.levelSub A m)
    (m : ℕ) (u : E m) :
    rpD_descOp hA T h m ((E.quotientMap hA) m u) = (E.quotientMap hA) m (T m u) := rfl

variable {ι : Type} [Fintype ι]

/-- The diagonal operator `(ξᵢ) ↦ (T ξᵢ)` on `∏ᵢ X → ∏ᵢ Y`. -/
def rpD_diagOp {X Y : ScBanach} (T : ScOperator X Y) :
    ScOperator (finPiSc fun _ : ι => X) (finPiSc fun _ : ι => Y) where
  lvl m := ContinuousLinearMap.pi fun i => (T m).comp (ContinuousLinearMap.proj i)
  incl_comm m x := funext fun i => T.incl_comm m (x i)

/-- **Diagonal families**: if `T` is in the class, so is `a ↦ diag T(a)`. -/
theorem rpD_isScFam_diag : ∀ {n : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {X Y : ScBanach} {B : Set W} {T : W → ScOperator X Y}, IsScFam n W X Y B T →
      IsScFam n W (finPiSc fun _ : ι => X) (finPiSc fun _ : ι => Y) B
        (fun a => rpD_diagOp (T a)) := by
  have hC : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {X Y : ScBanach} {B : Set W}
      {T : W → ScOperator X Y}, FamC B T →
        FamC (X := finPiSc fun _ : ι => X) (Y := finPiSc fun _ : ι => Y) B
          (fun a => rpD_diagOp (T a)) := by
    intro W _ _ X Y B T h m
    refine continuousOn_pi.2 fun i => ?_
    have hm : MapsTo (fun p : W × (∀ _ : ι, X m) => (p.1, p.2 i)) (B ×ˢ univ) (B ×ˢ univ) :=
      fun p hp => ⟨hp.1, mem_univ _⟩
    exact (h m).comp (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)).continuousOn
      hm
  intro n
  induction n with
  | zero => intro W _ _ X Y B T h; exact hC h
  | succ n ih =>
    intro W _ _ X Y B T h
    obtain ⟨h1, T', hD, h'⟩ := h
    refine ⟨hC h1, fun q => rpD_diagOp (T' q), fun m ξ a ha => ?_, ih h'⟩
    choose L hL hLv using fun i => hD m (ξ i) a ha
    exact ⟨ContinuousLinearMap.pi L, hasFDerivAt_pi.2 hL, fun b => funext fun i => hLv i b⟩

end Ops

/-! ## 2. The hypotheses, and the family in the chart -/

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **A smooth family of diffeomorphisms of `D` with compact support in `int D`**, parametrized
by the open set `V ⊆ W` (extended by the identity to the plane). -/
structure rpD_DiscFamily (V : Set W) (φ : W × (ℝ × ℝ) → ℝ × ℝ) : Prop where
  isOpen : IsOpen V
  smooth : ContDiff ℝ ∞ φ
  diffeo : ∀ v ∈ V, ∃ g : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ g ∧
    Function.LeftInverse g (fun x => φ (v, x)) ∧ Function.RightInverse g (fun x => φ (v, x))
  supp : ∃ K₀ : Set (ℝ × ℝ), IsCompact K₀ ∧ K₀ ⊆ rpD_intD ∧ ∀ v ∈ V, ∀ x ∉ K₀, φ (v, x) = x

/-- The family in the cylinder chart, `ψ_v = ι ∘ φ_v ∘ κ`. -/
def rpD_ψ (φ : W × (ℝ × ℝ) → ℝ × ℝ) : W × (ℝ × ℝ) → ℝ × ℝ := fun z => rpD_ι (φ (z.1, rpD_κ z.2))

@[simp] lemma rpD_ψ_ι (φ : W × (ℝ × ℝ) → ℝ × ℝ) (v : W) (x : ℝ × ℝ) :
    rpD_ψ φ (v, rpD_ι x) = rpD_ι (φ (v, x)) := by
  simp [rpD_ψ]

variable {V : Set W} {φ : W × (ℝ × ℝ) → ℝ × ℝ}

/-- **The transported family satisfies the hypotheses of the cylinder theorem.** -/
theorem rpD_toReparam (hF : rpD_DiscFamily V φ) : rp255_ReparamFamily V (rpD_ψ φ) where
  isOpen := hF.isOpen
  smooth := rpD_contDiff_ι.comp
    (hF.smooth.comp (contDiff_fst.prodMk (rpD_contDiff_κ.comp contDiff_snd)))
  diffeo v hv := by
    obtain ⟨g, hg, hl, hr⟩ := hF.diffeo v hv
    refine ⟨fun y => rpD_ι (g (rpD_κ y)), rpD_contDiff_ι.comp (hg.comp rpD_contDiff_κ),
      fun y => ?_, fun y => ?_⟩
    · change rpD_ι (g (rpD_κ (rpD_ι (φ (v, rpD_κ y))))) = y
      have e : g (φ (v, rpD_κ y)) = rpD_κ y := hl (rpD_κ y)
      rw [rpD_κ_ι, e, rpD_ι_κ]
    · change rpD_ι (φ (v, rpD_κ (rpD_ι (g (rpD_κ y))))) = y
      have e : φ (v, g (rpD_κ y)) = rpD_κ y := hr (rpD_κ y)
      rw [rpD_κ_ι, e, rpD_ι_κ]
  supp := by
    obtain ⟨K₀, hK, hKs, hK₀⟩ := hF.supp
    refine ⟨rpD_ι '' K₀, hK.image rpD_contDiff_ι.continuous, ?_, fun v hv y hy => ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      have : x.1 ^ 2 + x.2 ^ 2 < 1 := hKs hx
      exact rpD_ι_mem_openStrip (by linarith)
    · have h : rpD_κ y ∉ K₀ := fun h => hy ⟨_, h, rpD_ι_κ y⟩
      change rpD_ι (φ (v, rpD_κ y)) = y
      rw [hK₀ v hv _ h, rpD_ι_κ]

/-- `φ_v` maps `D` into `D`. -/
lemma rpD_mapsTo_D (hF : rpD_DiscFamily V φ) {v : W} (hv : v ∈ V) {x : ℝ × ℝ} (hx : x ∈ rpD_D) :
    φ (v, x) ∈ rpD_D := by
  obtain ⟨K₀, -, hKs, hK₀⟩ := hF.supp
  have hinj : ∀ v ∈ V, Function.Injective fun x => φ (v, x) := fun v hv => by
    obtain ⟨g, -, hgl, -⟩ := hF.diffeo v hv
    exact hgl.injective
  by_cases h : x ∈ K₀
  · exact rpD_intD_sub (hKs (rp255_mapsTo_K₀ hinj hK₀ hv h))
  · rw [hK₀ v hv x h]; exact hx

/-- The cut-off for the transported family. -/
lemma rpD_cut (hF : rpD_DiscFamily V φ) :
    ∃ K : Set (ℝ × ℝ), ∃ a : ℝ × ℝ → ℝ, IsCompact K ∧ K ⊆ openStrip ∧
      (rpD_toReparam hF).supp.choose ⊆ K ∧ ContDiff ℝ ∞ a ∧ tsupport a ⊆ K ∧
        ∀ x ∈ (rpD_toReparam hF).supp.choose, a x = 1 :=
  rp255_exists_cutoff (rpD_toReparam hF).supp.choose_spec.1
    (rpD_toReparam hF).supp.choose_spec.2.1

section Family

variable (hF : rpD_DiscFamily V φ) (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The family `T(v) = 1 - a · (·) + a · (· ∘ ψ_v)` on the cylinder scale. -/
def rpD_T : W → ScOperator (Zs δ h0 hmono ℓ) (Zs δ h0 hmono ℓ) :=
  rp255_TΦ (rpD_cut hF).choose_spec.choose_spec.1 (rpD_cut hF).choose_spec.choose_spec.2.1 ℓ δ h0
    hmono (rpD_cut hF).choose_spec.choose (rpD_ψ φ)

variable [FiniteDimensional ℝ W]

theorem rpD_isScFam_T (n : ℕ) :
    IsScFam n W (Zs δ h0 hmono ℓ) (Zs δ h0 hmono ℓ) V (rpD_T hF ℓ δ h0 hmono) := by
  obtain ⟨-, -, -, ha, haK, -⟩ := (rpD_cut hF).choose_spec.choose_spec
  exact rp255_isScFam_TΦ _ _ ℓ δ h0 hmono (rpD_toReparam hF)
    (rpD_toReparam hF).supp.choose_spec.2.1 (rpD_toReparam hF).supp.choose_spec.2.2 ha haK n

variable {hF ℓ δ h0 hmono}

/-- On every level, `T(v) u = u ∘ ψ_v` a.e. -/
theorem rpD_coeFn_T {v : W} (hv : v ∈ V) (m : ℕ) (u : H (ℓ + m) (δ_nonneg δ h0 hmono m)) :
    (valCLM _ _ (rpD_T hF ℓ δ h0 hmono v m u) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun y => valCLM _ _ u (rpD_ψ φ (v, y)) := by
  obtain ⟨-, -, -, ha, haK, ha1⟩ := (rpD_cut hF).choose_spec.choose_spec
  exact rp255_coeFn_TΦ _ _ ℓ δ h0 hmono (rpD_toReparam hF)
    (rpD_toReparam hF).supp.choose_spec.2.1 (rpD_toReparam hF).supp.choose_spec.2.2 ha haK ha1 hv
    m u

/-- **In the disc coordinate, `T(v) u = u ∘ φ_v` a.e. on `D`.** -/
theorem rpD_coeFn_T_disc {v : W} (hv : v ∈ V) (m : ℕ) (u : H (ℓ + m) (δ_nonneg δ h0 hmono m)) :
    ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)), x ∈ rpD_D →
      valCLM _ _ (rpD_T hF ℓ δ h0 hmono v m u) (rpD_ι x) = valCLM _ _ u (rpD_ι (φ (v, x))) := by
  have h := (rpD_ae_cyl_iff (S := rpD_D) subset_rfl).1
    ((rpD_coeFn_T (hF := hF) (h0 := h0) (hmono := hmono) hv m u).mono fun y hy _ => hy)
  filter_upwards [h] with x hx hxD
  rw [hx hxD, rpD_ψ_ι]

/-- **`T(v)` preserves the maps vanishing on `ι(D)`.** -/
theorem rpD_T_pres {v : W} (hv : v ∈ V) (m : ℕ) (u : (Zs δ h0 hmono ℓ) m)
    (hu : u ∈ (Zs δ h0 hmono ℓ).levelSub (rpD_van ℓ δ h0 hmono rpD_D rpD_measurableSet_D) m) :
    rpD_T hF ℓ δ h0 hmono v m u ∈
      (Zs δ h0 hmono ℓ).levelSub (rpD_van ℓ δ h0 hmono rpD_D rpD_measurableSet_D) m := by
  rw [rpD_mem_levelSub_iff subset_rfl] at hu ⊢
  obtain ⟨g, hg, hl, -⟩ := hF.diffeo v hv
  have hu' : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)), x ∈ rpD_D →
      valCLM (ℓ + m) (δ_nonneg δ h0 hmono m) u (rpD_ι (φ (v, x))) = 0 := by
    refine rpD_ae_transfer g (hg.differentiable (by simp)) (fun x hx => ⟨φ (v, x), ?_, hl x⟩) hu
    intro h
    exact hx fun hxD => h (rpD_mapsTo_D hF hv hxD)
  filter_upwards [rpD_coeFn_T_disc (hF := hF) hv m u, hu'] with x h1 h2 hxD
  rw [h1 hxD, h2 hxD]

end Family

/-! ## 3. The family on `H^{ℓ+m}(D)` -/

section DiscFamily

variable (hF : rpD_DiscFamily V φ) (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable [FiniteDimensional ℝ W]

open Classical in
/-- **The family `v ↦ (u ↦ u ∘ φ_v)` on `H^{ℓ+m}(D)`** (`0` for `v ∉ V`). -/
def rpD_TD (v : W) : ScOperator (rpD_HD ℓ δ h0 hmono) (rpD_HD ℓ δ h0 hmono) :=
  if hv : v ∈ V then
    rpD_descOp (rpD_isClosed_van ℓ δ h0 hmono rpD_D rpD_measurableSet_D) (rpD_T hF ℓ δ h0 hmono v)
      (fun m u hu => rpD_T_pres hv m u hu)
  else ScOperator.zeroOp _ _

lemma rpD_TD_mk {v : W} (hv : v ∈ V) (m : ℕ) (u : (Zs δ h0 hmono ℓ) m) :
    rpD_TD hF ℓ δ h0 hmono v m (rpD_mk ℓ δ h0 hmono rpD_D rpD_measurableSet_D m u) =
      rpD_mk ℓ δ h0 hmono rpD_D rpD_measurableSet_D m (rpD_T hF ℓ δ h0 hmono v m u) := by
  unfold rpD_TD
  rw [dif_pos hv]
  rfl

/-- The family on `H^{ℓ+m}(D)` is in the class `IsScFam n` for every `n`. -/
theorem rpD_isScFam_TD (n : ℕ) :
    IsScFam n W (rpD_HD ℓ δ h0 hmono) (rpD_HD ℓ δ h0 hmono) V (rpD_TD hF ℓ δ h0 hmono) :=
  IsScFam.descend hF.isOpen (rpD_mk ℓ δ h0 hmono rpD_D rpD_measurableSet_D)
    (rpD_mk_surjective ℓ δ h0 hmono rpD_D rpD_measurableSet_D)
    (S := fun a => (rpD_mk ℓ δ h0 hmono rpD_D rpD_measurableSet_D).comp
      ((rpD_T hF ℓ δ h0 hmono a).comp (ScOperator.id _)))
    (fun _ ha m x => rpD_TD_mk hF ℓ δ h0 hmono ha m x)
    ((rpD_isScFam_T hF ℓ δ h0 hmono n).sandwich _ _)

/-- The `ℝⁿ`-valued family, componentwise. -/
def rpD_TDn (n : ℕ) (v : W) : ScOperator (rpD_HDn ℓ δ h0 hmono n) (rpD_HDn ℓ δ h0 hmono n) :=
  rpD_diagOp (rpD_TD hF ℓ δ h0 hmono v)

theorem rpD_isScFam_TDn (n k : ℕ) :
    IsScFam k W (rpD_HDn ℓ δ h0 hmono n) (rpD_HDn ℓ δ h0 hmono n) V (rpD_TDn hF ℓ δ h0 hmono n) :=
  rpD_isScFam_diag (rpD_isScFam_TD hF ℓ δ h0 hmono k)

end DiscFamily

/-! ## 4. Theorem 2.55 on the disc -/

section Main

variable [FiniteDimensional ℝ W]

open Classical in
/-- **The map `Φ(v, u) = u ∘ φ_v`** on `V ⊕ H^{ℓ+m}(D, ℝⁿ)` (`0` if the hypotheses do not
hold). -/
def rpD_Φ (φ : W × (ℝ × ℝ) → ℝ × ℝ) (V : Set W) (n ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
    (hmono : StrictMono δ) :
    ((ScBanach.const W).prod (rpD_HDn ℓ δ h0 hmono n)) 0 → (rpD_HDn ℓ δ h0 hmono n) 0 :=
  if hF : rpD_DiscFamily V φ then famMap (rpD_TDn hF ℓ δ h0 hmono n) else fun _ => 0

/-- **Theorem 2.55** (HWZ, *Applications of Polyfold Theory I*, p. 56) on the closed unit disc
`D`: for a smooth family `φ` of diffeomorphisms of `D` with compact support in `int D` (uniform in
`v`), parametrized by an open `V` in a finite-dimensional space, the map
`Φ : V ⊕ E → E`, `Φ(v, u) = u ∘ φ_v`, is sc-smooth, where `E_m = H^{ℓ+m}(D, ℝⁿ)` (the memoir:
`ℓ = 3`).  The second part says what `Φ` does: if `uᵢ` represent the components of an element
(every element is of this form, `rpD_mk_surjective`), then `Φ(v, [u]) = [w]` with
`wᵢ(ι x) = uᵢ(ι(φ_v x))` for a.e. `x ∈ D`; the classes are the a.e. classes on `D` of the
functions `x ↦ uᵢ(ι x)` (`rpD_mk_eq_iff`). -/
theorem memoir_theorem_2_55_disc (hF : rpD_DiscFamily V φ) (n ℓ : ℕ) (δ : ℕ → ℝ)
    (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) :
    IsScSmooth (famDom (rpD_HDn ℓ δ h0 hmono n) V) (rpD_Φ φ V n ℓ δ h0 hmono) ∧
      ∀ v ∈ V, ∀ u : Fin n → (Zs δ h0 hmono ℓ) 0, ∃ w : Fin n → (Zs δ h0 hmono ℓ) 0,
        rpD_Φ φ V n ℓ δ h0 hmono
            (v, fun i => rpD_mk ℓ δ h0 hmono rpD_D rpD_measurableSet_D 0 (u i)) =
          (fun i => rpD_mk ℓ δ h0 hmono rpD_D rpD_measurableSet_D 0 (w i)) ∧
        ∀ i, ∀ᵐ x ∂(volume.restrict rpD_D),
          valCLM _ _ (w i) (rpD_ι x) = valCLM _ _ (u i) (rpD_ι (φ (v, x))) := by
  have e : rpD_Φ φ V n ℓ δ h0 hmono = famMap (rpD_TDn hF ℓ δ h0 hmono n) := by
    rw [rpD_Φ, dif_pos hF]
  rw [e]
  refine ⟨fun k => (rpD_isScFam_TDn hF ℓ δ h0 hmono n k).isSck hF.isOpen, fun v hv u => ?_⟩
  refine ⟨fun i => rpD_T hF ℓ δ h0 hmono v 0 (u i), funext fun i => ?_, fun i => ?_⟩
  · exact rpD_TD_mk hF ℓ δ h0 hmono hv 0 (u i)
  · rw [ae_restrict_iff' rpD_measurableSet_D]
    exact rpD_coeFn_T_disc (hF := hF) hv 0 (u i)

end Main

/-! ## 5. A witness: rotations of `D` cut off near the boundary -/

/-- The cut-off `χ(r) = 1` for `r ≤ 1/8`, `0` for `r ≥ 1/4`. -/
def rpD_χ (r : ℝ) : ℝ := Real.smoothTransition (2 - 8 * r)

/-- Rotation of the plane about `0` by the angle `v χ(|x|²)`. -/
def rpD_rot (z : ℝ × (ℝ × ℝ)) : ℝ × ℝ :=
  (Real.cos (z.1 * rpD_χ (z.2.1 ^ 2 + z.2.2 ^ 2)) * z.2.1 -
      Real.sin (z.1 * rpD_χ (z.2.1 ^ 2 + z.2.2 ^ 2)) * z.2.2,
    Real.sin (z.1 * rpD_χ (z.2.1 ^ 2 + z.2.2 ^ 2)) * z.2.1 +
      Real.cos (z.1 * rpD_χ (z.2.1 ^ 2 + z.2.2 ^ 2)) * z.2.2)

lemma rpD_contDiff_χ : ContDiff ℝ ∞ rpD_χ :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp
    (contDiff_const.sub (contDiff_const.mul contDiff_id))

lemma rpD_contDiff_rot : ContDiff ℝ ∞ rpD_rot := by
  have h1 : ContDiff ℝ ∞ fun z : ℝ × (ℝ × ℝ) => z.2.1 := contDiff_fst.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun z : ℝ × (ℝ × ℝ) => z.2.2 := contDiff_snd.comp contDiff_snd
  have hθ : ContDiff ℝ ∞ fun z : ℝ × (ℝ × ℝ) => z.1 * rpD_χ (z.2.1 ^ 2 + z.2.2 ^ 2) :=
    contDiff_fst.mul (rpD_contDiff_χ.comp ((h1.pow 2).add (h2.pow 2)))
  exact (((Real.contDiff_cos.comp hθ).mul h1).sub ((Real.contDiff_sin.comp hθ).mul h2)).prodMk
    (((Real.contDiff_sin.comp hθ).mul h1).add ((Real.contDiff_cos.comp hθ).mul h2))

/-- `φ_{-v} ∘ φ_v = id`. -/
lemma rpD_rot_inv (v : ℝ) (x : ℝ × ℝ) : rpD_rot (-v, rpD_rot (v, x)) = x := by
  obtain ⟨s, t⟩ := x
  set θ := v * rpD_χ (s ^ 2 + t ^ 2) with hθ
  have hc := Real.sin_sq_add_cos_sq θ
  have hr : (Real.cos θ * s - Real.sin θ * t) ^ 2 + (Real.sin θ * s + Real.cos θ * t) ^ 2 =
      s ^ 2 + t ^ 2 := by
    linear_combination (s ^ 2 + t ^ 2) * hc
  simp only [rpD_rot]
  rw [← hθ, hr, neg_mul, ← hθ, Real.cos_neg, Real.sin_neg]
  refine Prod.ext ?_ ?_
  · simp only
    linear_combination s * hc
  · simp only
    linear_combination t * hc

lemma rpD_χ_eq_zero {r : ℝ} (hr : 1 / 4 ≤ r) : rpD_χ r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The compact `K₀ = [-1/2, 1/2]²` in `int D`. -/
def rpD_K₀ : Set (ℝ × ℝ) := Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Icc (-1 / 2 : ℝ) (1 / 2)

lemma rpD_rot_eq_of_notMem (v : ℝ) {x : ℝ × ℝ} (hx : x ∉ rpD_K₀) : rpD_rot (v, x) = x := by
  obtain ⟨s, t⟩ := x
  have hy : 1 / 4 ≤ s ^ 2 + t ^ 2 := by
    simp only [rpD_K₀, mem_prod, mem_Icc, not_and_or, not_le] at hx
    rcases hx with (h | h) | (h | h) <;> nlinarith [sq_nonneg s, sq_nonneg t]
  simp only [rpD_rot]
  rw [rpD_χ_eq_zero hy, mul_zero, Real.cos_zero, Real.sin_zero]
  refine Prod.ext ?_ ?_ <;> simp only <;> ring

/-- **The witness**: the cut-off rotations of `D` satisfy the hypotheses, with `V = ℝ`. -/
theorem rpD_rotFamily : rpD_DiscFamily (univ : Set ℝ) rpD_rot where
  isOpen := isOpen_univ
  smooth := rpD_contDiff_rot
  diffeo v _ := ⟨fun x => rpD_rot (-v, x),
    rpD_contDiff_rot.comp (contDiff_const.prodMk contDiff_id),
    fun x => rpD_rot_inv v x,
    fun x => by simpa using rpD_rot_inv (-v) x⟩
  supp := ⟨rpD_K₀, isCompact_Icc.prod isCompact_Icc, fun x hx => by
      simp only [rpD_K₀, mem_prod, mem_Icc] at hx
      show x.1 ^ 2 + x.2 ^ 2 < 1
      nlinarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2],
    fun v _ x hx => rpD_rot_eq_of_notMem v hx⟩

/-- The family is not trivial: `φ_π` moves `(1/4, 0)` to `(-1/4, 0)`. -/
theorem rpD_rot_ne_id : rpD_rot (Real.pi, ((1 / 4 : ℝ), (0 : ℝ))) ≠ ((1 / 4 : ℝ), (0 : ℝ)) := by
  have hχ : rpD_χ ((1 / 4 : ℝ) ^ 2 + (0 : ℝ) ^ 2) = 1 :=
    Real.smoothTransition.one_of_one_le (by norm_num)
  simp only [rpD_rot, hχ, mul_one, Real.cos_pi, Real.sin_pi]
  intro h
  have := congrArg Prod.fst h
  norm_num at this

/-- The theorem applies to the witness, for maps into `ℝ²`, `ℓ = 3` and the weights `δ_m = m`. -/
example : IsScSmooth (famDom (rpD_HDn 3 (fun m : ℕ => (m : ℝ)) (Nat.cast_nonneg 0)
    Nat.strictMono_cast 2) (univ : Set ℝ))
    (rpD_Φ rpD_rot univ 2 3 (fun m : ℕ => (m : ℝ)) (Nat.cast_nonneg 0) Nat.strictMono_cast) :=
  (memoir_theorem_2_55_disc rpD_rotFamily 2 3 _ _ _).1

end GWMemoir.Reparam255Disc
