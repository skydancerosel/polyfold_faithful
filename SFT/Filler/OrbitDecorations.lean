import SFT.Filler.OrbitBundleChart

/-!
# The strong bundle and the Cauchy–Riemann section do not depend on the decorations

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), 3.7.1, B.1 (the coordinates of the natural gluing parameters for two choices of decorations).

The bundle `𝓔 = ā^* X₀^{2,δ}` (`EBun`) uses the coordinate `ā ∈ ℂ` of the gluing parameter for two decorations `(x₀, y₀)`.  For `(x₁, y₁) = (c ∗ x₀, c' ∗ y₀)` the
polar coordinates are rotated: `σ⁺(s, t) ↦ σ⁺(s, t - c)`, `σ⁻(s', t') ↦ σ⁻(s', t' + c')`, and `ā` is multiplied by a unit.

* `rotPair θ θ'`: the rotation of the two components of `H^{ℓ,δ}(D, ℝ × ℝⁿ)`; `rhoOp_rotPair`: the projections `π̂_a` for the two parameters correspond to each other.
* **`IsCR.rot`**: `IsCR` for `(x₀, y₀)` and `ξ` gives `IsCR` for `(x₁, y₁)` and the rotated `ξ`.
* **`decMap`**, **`isStrongBundleMapOn_decMap`**, `decMap_decMap`: the strong bundle isomorphism `𝓔_{(x₀, y₀)} → 𝓔_{(x₁, y₁)}` over the identity of `Y`.
* **`decMap_dbarY`**: it maps `∂̄` to `∂̄`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module MeasureTheory
open scoped ContDiff Manifold
open Polyfold Polyfold.MPolyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck SFT.Fredholm

noncomputable section

namespace SFT.Filler

open PointedDisk DiskPair

/-! ## 1. Rotations -/

section Rot

variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {ι : Type} [Fintype ι]

/-- `u ↦ u(s, t - θ)` on `ℝ⁺ × S¹`. -/
def rotP (θ : ℝ) : ScOperator (scHalfPosOff ℓ δ h0 hmono) (scHalfPosOff ℓ δ h0 hmono) :=
  resOp (Trans257.tr257_shSc δ h0 hmono ℓ (0, θ)) (Ioi 0) (Ioi 0) measurableSet_Ioi measurableSet_Ioi

/-- `v ↦ v(s', t' - θ)` on `ℝ⁻ × S¹`. -/
def rotN (θ : ℝ) : ScOperator (scHalfNegOff ℓ δ h0 hmono) (scHalfNegOff ℓ δ h0 hmono) :=
  resOp (Trans257.tr257_shSc δ h0 hmono ℓ (0, θ)) (Iio 0) (Iio 0) measurableSet_Iio measurableSet_Iio

variable (ι) in
/-- `(u, v) ↦ (u(s, t - θ), v(s', t' - θ'))`. -/
def rotPair (θ θ' : ℝ) : ScOperator (pairSc ℓ δ h0 hmono ι) (pairSc ℓ δ h0 hmono ι) :=
  prodOp (vecOp (rotP ℓ δ h0 hmono θ)) (vecOp (rotN ℓ δ h0 hmono θ'))

variable {ℓ δ h0 hmono}

lemma keeps_sh (θ : ℝ) (I : Set ℝ) : Keeps (Trans257.tr257_shSc δ h0 hmono ℓ (0, θ)) I I := fun _ _ hu =>
  van_shH hu 0 θ fun s hs => by rwa [sub_zero]

lemma rotPair_pairMk (θ θ' : ℝ) (m : ℕ) (u v : ι → H (ℓ + m) (δ_nonneg δ h0 hmono m)) :
    rotPair ℓ δ h0 hmono ι θ θ' m (pairMk m u v) = pairMk m (fun i => shH 0 θ (u i)) fun i => shH 0 θ' (v i) :=
  Prod.ext (funext fun i => resOp_mk (keeps_sh θ _) _ _ m (u i)) (funext fun i => resOp_mk (keeps_sh θ' _) _ _ m (v i))

/-- Translations by equal elements of `ℝ × S¹` are equal. -/
lemma shH_congr {n : ℕ} {d : ℝ} {hd : 0 ≤ d} (R : ℝ) {ϑ ϑ' : ℝ} (h : (ϑ : S1) = (ϑ' : S1)) (u : H n hd) : shH R ϑ u = shH R ϑ' u := by
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ)) (x := ϑ - ϑ')).1 (by rw [AddCircle.coe_sub, h, sub_self])
  have e : ϑ = ϑ' + k := by rw [zsmul_eq_mul, mul_one] at hk; linarith
  rw [e, shH_int]

/-- The rotations by `(-θ, -θ')` and `(θ, θ')` are inverse to each other. -/
lemma rotPair_rotPair {θ θ' τ τ' : ℝ} (h : (τ : S1) = -(θ : S1)) (h' : (τ' : S1) = -(θ' : S1)) (m : ℕ) (x : (pairSc ℓ δ h0 hmono ι) m) :
    rotPair ℓ δ h0 hmono ι τ τ' m (rotPair ℓ δ h0 hmono ι θ θ' m x) = x := by
  obtain ⟨u, v, rfl⟩ := pairMk_surjective m x
  have key : ∀ {τ θ : ℝ}, (τ : S1) = -(θ : S1) → ∀ w : H (ℓ + m) (δ_nonneg δ h0 hmono m), shH 0 τ (shH 0 θ w) = w := fun {τ θ} h w => by
    rw [shH_comp_shH, add_zero, shH_congr 0 (ϑ' := 0) (by rw [AddCircle.coe_add, h, neg_add_cancel]; rfl), shH_zero_zero]
  rw [rotPair_pairMk, rotPair_pairMk]
  simp only [key h, key h']

variable {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **The gluing of rotated pairs** is the rotated gluing for another twist. -/
lemma plusRep_rot {n : ℕ} {d : ℝ} {hd : 0 ≤ d} (R : ℝ) {ϑ ϑ₁ θ θ' : ℝ} (h : (ϑ₁ : S1) = (ϑ : S1) + θ - θ') (u v : H n hd) :
    plusRep hβ R ϑ₁ (shH 0 θ u) (shH 0 θ' v) = shH 0 θ (plusRep hβ R ϑ u v) := by
  rw [plusRep, plusRep, map_add, shH_mulHL (m1 hβ R n) (m1 hβ R n) 0 θ (fun s => by rw [sub_zero]),
    shH_mulHL (m2 hβ R n) (m2 hβ R n) 0 θ (fun s => by rw [sub_zero]), shH_comp_shH, shH_comp_shH, add_zero, zero_add,
    shH_congr R (ϑ := ϑ₁ + θ') (ϑ' := θ + ϑ) (by rw [AddCircle.coe_add, AddCircle.coe_add, h]; abel)]

/-- The formula for `π̂_a` on representatives. -/
lemma rhoOp_pairMk {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 2) (m : ℕ) (u v : ι → H (ℓ + m) (δ_nonneg δ h0 hmono m)) :
    rhoOp ℓ δ h0 hmono hβ a m (pairMk m u v) = pairMk m
      (fun i => mulHL _ (m3 hβ (glLength a) (ℓ + m)) (plusRep hβ (glLength a) (glTwist a) (u i) (v i)))
      (fun i => shH (-glLength a) (-glTwist a) (mulHL _ (m4 hβ (glLength a) (ℓ + m)) (plusRep hβ (glLength a) (glTwist a) (u i) (v i)))) := by
  have key : ∀ i, piHatOp ℓ δ h0 hmono hβ a m (qPo ℓ δ h0 hmono m (u i), qNo ℓ δ h0 hmono m (v i)) =
      (qPo ℓ δ h0 hmono m (mulHL _ (m3 hβ (glLength a) (ℓ + m)) (plusRep hβ (glLength a) (glTwist a) (u i) (v i))),
        qNo ℓ δ h0 hmono m (shH (-glLength a) (-glTwist a) (mulHL _ (m4 hβ (glLength a) (ℓ + m))
          (plusRep hβ (glLength a) (glTwist a) (u i) (v i))))) := fun i => by
    have e1 : ∀ y, piHatOp ℓ δ h0 hmono hβ a m y = piHatLvl ℓ δ h0 hmono hβ (two_le_glLength ha ha') (glTwist a) m y := fun y => by
      change piHatT ℓ δ h0 hmono hβ m a y = _
      unfold piHatT
      rw [dif_pos ⟨ha, ha'⟩]
    refine (e1 _).trans (Prod.ext ?_ ?_)
    · exact (sub_eq_self (a := qPo ℓ δ h0 hmono m (mulHL _ (m3 hβ (glLength a) (ℓ + m)) (plusRep hβ (glLength a) (glTwist a) (u i) (v i))))).2
        (map_zero (WPh ℓ δ h0 hmono hβ (R := glLength a) m))
    · exact (add_eq_left (a := qNo ℓ δ h0 hmono m (shH (-glLength a) (-glTwist a) (mulHL _ (m4 hβ (glLength a) (ℓ + m))
        (plusRep hβ (glLength a) (glTwist a) (u i) (v i)))))).2 (map_zero (WNh ℓ δ h0 hmono hβ (R := glLength a) (glTwist a) m))
  exact Prod.ext (funext fun i => congrArg Prod.fst (key i)) (funext fun i => congrArg Prod.snd (key i))

/-- **`π̂` and rotations**: `π̂_{a₁} ∘ rot = rot ∘ π̂_a` for parameters with the same length and `ϑ(a₁) = ϑ(a) + θ - θ'`. -/
theorem rhoOp_rotPair {a a₁ : ℂ} (hn : ‖a₁‖ = ‖a‖) (ha' : ‖a‖ < 1 / 2) {θ θ' : ℝ} (h : a ≠ 0 → (glTwist a₁ : S1) = (glTwist a : S1) + θ - θ') (m : ℕ)
    (x : (pairSc ℓ δ h0 hmono ι) m) :
    rhoOp ℓ δ h0 hmono hβ a₁ m (rotPair ℓ δ h0 hmono ι θ θ' m x) = rotPair ℓ δ h0 hmono ι θ θ' m (rhoOp ℓ δ h0 hmono hβ a m x) := by
  by_cases ha : a = 0
  · have ha₁ : a₁ = 0 := norm_eq_zero.1 (by rw [hn, ha, norm_zero])
    rw [ha, ha₁, rhoOp_zero, rhoOp_zero]
  · have ha₁ : a₁ ≠ 0 := norm_ne_zero_iff.1 (by rw [hn]; exact norm_ne_zero_iff.2 ha)
    have hl : glLength a₁ = glLength a := by rw [glLength, glLength, hn]
    obtain ⟨u, v, rfl⟩ := pairMk_surjective m x
    rw [rotPair_pairMk, rhoOp_pairMk hβ ha₁ (hn ▸ ha'), rhoOp_pairMk hβ ha ha', rotPair_pairMk, hl]
    simp only [plusRep_rot hβ (glLength a) (h ha)]
    refine Prod.ext (funext fun i => congrArg (qPo ℓ δ h0 hmono m) ?_) (funext fun i => congrArg (qNo ℓ δ h0 hmono m) ?_)
    · exact (shH_mulHL _ _ 0 θ (fun s => by rw [sub_zero]) _).symm
    · beta_reduce
      rw [← shH_mulHL (m4 hβ (glLength a) (ℓ + m)) (m4 hβ (glLength a) (ℓ + m)) 0 θ (fun s => by rw [sub_zero]), shH_comp_shH, shH_comp_shH, add_zero,
        zero_add]
      refine shH_congr _ ?_ _
      rw [AddCircle.coe_add, AddCircle.coe_add, AddCircle.coe_neg, AddCircle.coe_neg, h ha]; abel

end Rot

/-! ## 2. Maps of trivial strong bundles over a smooth map of the base -/

section Base

variable {W W' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W']
  {B : Set W} {B' : Set W'}

/-- **`(a, ξ) ↦ (r(a), ξ)`** is a strong bundle map `B ◁ F → B' ◁ F` for a smooth `r`. -/
theorem isStrongBundleMapOn_base (hB : IsOpen B) (b₀ : B) (hB' : IsOpen B') (b₀' : B') (F : ScBanach) {r : B → B'} {ρ : W → W'} (hρ : ContDiffOn ℝ ∞ ρ B)
    (hr : ∀ b : B, ((r b : B') : W') = ρ b) :
    IsStrongBundleMapOn (trivB hB b₀ F) (trivB hB' b₀' F) r (fun y => ((r y.1, y.2) : TrivTot B' F)) univ := by
  classical
  have hU := relOpen_const hB
  have hrep : ∀ p : W × F 0, p.1 ∈ B → ((trivChart hB' b₀' F).toPartialEquiv ∘ (fun y : TrivTot B F => ((r y.1, y.2) : TrivTot B' F)) ∘
      (trivChart hB b₀ F).toPartialEquiv.symm) p = (ρ p.1, p.2) := fun p hp => by
    have h1 : (((trivChart hB b₀ F).toPartialEquiv.symm p).1 : W) = p.1 := by
      change ((if h : p.1 ∈ B then (⟨p.1, h⟩ : B) else b₀ : B) : W) = p.1
      rw [dif_pos hp]
    change (((r ((trivChart hB b₀ F).toPartialEquiv.symm p).1 : B') : W'), _) = _
    rw [hr, h1]; rfl
  have hmem : ∀ w ∈ B, ρ w ∈ B' := fun w hw => by rw [← hr ⟨w, hw⟩]; exact (r ⟨w, hw⟩).2
  have himg : (trivChart hB b₀ F).toPartialEquiv '' (trivProj B F ⁻¹' (univ : Set B)) = B ×ˢ (univ : Set (F 0)) := by
    ext p
    constructor
    · rintro ⟨y, -, rfl⟩; exact ⟨y.1.2, mem_univ _⟩
    · rintro ⟨h, -⟩; exact ⟨(⟨p.1, h⟩, p.2), mem_univ _, rfl⟩
  have hK : (trivChart hB' b₀' F).K = B' ×ˢ (univ : Set (F 0)) := image_id _
  have hs : ∀ G : ScBanach, IsScSmooth (E := (ScBanach.const W).prod G) (F := (ScBanach.const W').prod G) (B ×ˢ (univ : Set (G 0))) fun p => (ρ p.1, p.2) :=
    fun G => by
      have hP := (hU.prod_univ G).isScDomain
      have h1 : IsScSmooth (E := (ScBanach.const W).prod G) (F := ScBanach.const W') (B ×ˢ (univ : Set (G 0))) fun p => ρ p.1 :=
        IsScSmooth.of_contDiffOn_finiteDimensional hP (hρ.comp contDiff_fst.contDiffOn fun x hx => hx.1)
      exact IsScSmooth.scPair hP h1 ((sndSc (ScBanach.const W) G).isScSmooth hP)
  refine isStrongBundleMapOn_of_rep isOpen_univ (fun x _ => ?_) fun x _ => ⟨trivChart hB b₀ F, trivChart_mem hB b₀ F,
    trivChart hB' b₀' F, trivChart_mem hB' b₀' F, univ, isOpen_univ, mem_univ _, fun _ _ => mem_univ _, subset_rfl, fun _ _ => mem_univ _, ?_⟩
  · refine ⟨(trivFib F (r x)).symm.toLinearMap.comp (trivFib F x).toLinearMap, ?_⟩
    rintro ⟨⟨a, v⟩, h⟩
    have h : a = x := h
    subst h; rfl
  · refine ⟨?_, ?_, ?_⟩
    · rw [himg, hK]
      have hP := hU.prod_univ F
      refine (isScSmoothRetractMap_iff_exists hP.isScRetract).2 ⟨fun p hp => ?_, ScRetraction.id hP, image_id _, ?_⟩
      · rw [hrep p hp.1]; exact ⟨hmem _ hp.1, mem_univ _⟩
      · exact (hs F).congr hP.isScDomain fun p hp => (hrep p hp.1).symm
    · rw [himg, hK]
      have hP := hU.prod_univ F.shift
      have hrep1 : ∀ p : W × F 1, p.1 ∈ B → shiftFiber (E := ScBanach.const W) (F := F) (E' := ScBanach.const W') (F' := F)
          ((trivChart hB' b₀' F).toPartialEquiv ∘ (fun y : TrivTot B F => ((r y.1, y.2) : TrivTot B' F)) ∘
            (trivChart hB b₀ F).toPartialEquiv.symm) p = (ρ p.1, p.2) := fun p hp => by
        have h2 := hrep (p.1, F.toBase 1 p.2) hp
        refine Prod.ext (congrArg (fun q : W' × F 0 => q.1) h2) ?_
        refine (congrArg (fun q : W' × F 0 => invFun (F.toBase 1) q.2) h2).trans ?_
        exact leftInverse_invFun (F.toBase_injective 1) _
      refine (isScSmoothRetractMap_iff_exists hP.isScRetract).2 ⟨fun p hp => ?_, ScRetraction.id hP, image_id _, ?_⟩
      · have h2 := hrep1 p hp.1
        exact ⟨(congrArg Prod.fst h2).symm ▸ hmem _ hp.1, mem_univ _⟩
      · exact (hs F.shift).congr hP.isScDomain fun p hp => (hrep1 p hp.1).symm
    · rintro ⟨a, v⟩ - h
      exact h

end Base

/-! ## 3. The Cauchy–Riemann operator in rotated coordinates -/

section Values

variable {ι : Type} [Fintype ι]

/-- **`½(∂_s w + 𝐉(w̄) ∂_t w)` commutes with translations in `t`**, for functions which are 1-periodic in `t`. -/
lemma dbarAt_rot (A : (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι) {w w₁ : ℝ × ℝ → SFT.Orbit.Tgt ι} {θ : ℝ}
    (h : ∀ z z' : ℝ × ℝ, z'.1 = z.1 → (z'.2 : S1) = (z.2 : S1) - (θ : S1) → w₁ z = w z') (z : ℝ × ℝ) :
    (DifferentiableAt ℝ w (shT 0 θ z) → DifferentiableAt ℝ w₁ z) ∧ SFT.Orbit.dbarAt A w₁ z = SFT.Orbit.dbarAt A w (shT 0 θ z) := by
  obtain ⟨k, hk⟩ := rot_int θ z.2
  have e : shT 0 θ z = z + (0, k - θ) := Prod.ext (by simp [Neck.shT]) (by simp only [Neck.shT, hk, Prod.snd_add]; ring)
  have h1 : w₁ = fun z => w (z + (0, k - θ)) := funext fun z' => h z' _ (by simp) (by
    simp only [Prod.snd_add, AddCircle.coe_add, AddCircle.coe_sub]
    have : ((k : ℝ) : S1) = 0 := (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨k, by simp⟩
    rw [this, zero_sub, sub_eq_add_neg])
  constructor
  · intro hd
    rw [e] at hd
    rw [h1]
    exact hd.comp z ((differentiableAt_id).add_const _)
  · have h2 : fderiv ℝ w₁ z = fderiv ℝ w (z + (0, k - θ)) := by rw [h1]; exact fderiv_comp_add_right _
    rw [SFT.Orbit.dbarAt, SFT.Orbit.dbarAt, h2, e, h1]

/-- The values of a rotated element. -/
lemma vfn_rot {I : Set ℝ} {E : ScBanach} (M : SFT.Orbit.SobModel I E) {m : ℕ} (θ : ℝ) (u : Option ι → H (M.k m) (M.δ_nonneg m)) :
    ∀ᵐ z ∂cyl, z.1 ∈ I → M.vfn (fun o => M.π m (shH 0 θ (u o))) z = M.vfn (fun o => M.π m (u o)) (shT 0 θ z) := by
  have h1 : ∀ᵐ z ∂cyl, ∀ o, z.1 ∈ I → M.fn (M.π m (shH 0 θ (u o))) z = M.fn (M.π m (u o)) (shT 0 θ z) := ae_all_iff.2 fun o => by
    filter_upwards [M.fn_π (shH 0 θ (u o)), (measurePreserving_shT 0 θ).quasiMeasurePreserving.ae (M.fn_π (u o)), val_shH 0 θ (u o)] with z e1 e2 e3 hz
    rw [e1 hz, e2 (by simpa [Neck.shT] using hz)]
    exact e3
  filter_upwards [h1] with z hz hI
  exact congrArg (SFT.Orbit.vecE ι) (funext fun o => hz o hI)

/-- **The Cauchy–Riemann equation in rotated coordinates.** -/
lemma cr_rot {I : Set ℝ} {E : ScBanach} (M : SFT.Orbit.SobModel I E) {m : ℕ} (θ : ℝ) (u : Option ι → H (M.k m) (M.δ_nonneg m))
    (A : (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι) {w w₁ : ℝ × ℝ → SFT.Orbit.Tgt ι}
    (h : ∀ z z' : ℝ × ℝ, z'.1 = z.1 → (z'.2 : S1) = (z.2 : S1) - (θ : S1) → w₁ z = w z')
    (hw : ∀ᵐ z ∂cyl, z.1 ∈ I → DifferentiableAt ℝ w z ∧ M.vfn (fun o => M.π m (u o)) z = SFT.Orbit.dbarAt A w z) :
    ∀ᵐ z ∂cyl, z.1 ∈ I → DifferentiableAt ℝ w₁ z ∧ M.vfn (fun o => M.π m (shH 0 θ (u o))) z = SFT.Orbit.dbarAt A w₁ z := by
  filter_upwards [vfn_rot M θ u, (measurePreserving_shT 0 θ).quasiMeasurePreserving.ae hw] with z e1 e2 hz
  obtain ⟨h1, h2⟩ := e2 (by simpa [Neck.shT] using hz)
  exact ⟨(dbarAt_rot A h z).1 h1, by rw [e1 hz, h2, (dbarAt_rot A h z).2]⟩

/-- `⊕̂_a` on representatives. -/
lemma glueZ_pairMk {ℓ : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β) (R ϑ : ℝ) (m : ℕ)
    (u v : Option ι → H (ℓ + m) (δ_nonneg δ h0 hmono m)) : SFT.Orbit.glueZ ℓ δ h0 hmono hβ R ϑ m (pairMk m u v) =
      fun i => (SFT.Orbit.modZ ℓ δ h0 hmono R).π m (plusRep hβ R ϑ (u i) (v i)) :=
  funext fun i => (map_add ((SFT.Orbit.modZ ℓ δ h0 hmono R).π m) (mulHL _ (m1 hβ R (ℓ + m)) (u i)) (mulHL _ (m2 hβ R (ℓ + m)) (shH R ϑ (v i)))).symm

end Values

/-! ## 4. Two choices of decorations -/

section Dec

variable {n : ℕ} {D : DiskPair}

/-- A real number that represents an element of `S¹`. -/
def s1Rep (c : S1) : ℝ := surjInv (QuotientAddGroup.mk_surjective) c

@[simp] lemma coe_s1Rep (c : S1) : (s1Rep c : S1) = c := surjInv_eq QuotientAddGroup.mk_surjective c

lemma readP_dec {x₀ x₁ : D.X.Dec} {θ : ℝ} (hθ : (θ : S1) = x₁ -ᵥ x₀) (f : D.X.Punct → Tgt n) (z z' : ℝ × ℝ) (h1 : z'.1 = z.1)
    (h2 : (z'.2 : S1) = (z.2 : S1) - (θ : S1)) : readP x₁ f z = readP x₀ f z' := by
  obtain ⟨s, t⟩ := z
  obtain ⟨s', t'⟩ := z'
  obtain rfl : s' = s := h1
  have h2 : (t' : S1) = (t : S1) - (θ : S1) := h2
  have e : ∀ p, sigmaP x₁ p = sigmaP x₀ (turnP (-(θ : S1)) p) := fun p => by
    rw [hθ]; conv_lhs => rw [← vsub_vadd x₁ x₀]
    exact sigmaP_vadd _ _ _
  unfold readP
  simp only [e, turnP, h2, sub_eq_add_neg]

lemma readN_dec {y₀ y₁ : D.Y.Dec} {θ : ℝ} (hθ : (θ : S1) = -(y₁ -ᵥ y₀)) (f : D.Y.Punct → Tgt n) (z z' : ℝ × ℝ) (h1 : z'.1 = z.1)
    (h2 : (z'.2 : S1) = (z.2 : S1) - (θ : S1)) : readN y₁ f z = readN y₀ f z' := by
  obtain ⟨s, t⟩ := z
  obtain ⟨s', t'⟩ := z'
  obtain rfl : s' = s := h1
  have h2 : (t' : S1) = (t : S1) - (θ : S1) := h2
  have e : ∀ p, sigmaN y₁ p = sigmaN y₀ (turnN (-(θ : S1)) p) := fun p => by
    rw [hθ, neg_neg]; conv_lhs => rw [← vsub_vadd y₁ y₀]
    exact sigmaN_vadd _ _ _
  unfold readN
  simp only [e, turnN, h2, sub_eq_add_neg]

lemma readGl_dec {x₀ x₁ : D.X.Dec} {y₀ y₁ : D.Y.Dec} {a : D.GluePar} (ha : a.abs ≠ 0) {θ : ℝ} (hθ : (θ : S1) = x₁ -ᵥ x₀)
    (w : D.X.Pt × D.Y.Pt → Tgt n) (z z' : ℝ × ℝ) (h1 : z'.1 = z.1) (h2 : (z'.2 : S1) = (z.2 : S1) - (θ : S1)) :
    readGl x₁ y₁ a w z = readGl x₀ y₀ a w z' := by
  obtain ⟨s, t⟩ := z
  obtain ⟨s', t'⟩ := z'
  obtain rfl : s' = s := h1
  have h2 : (t' : S1) = (t : S1) - (θ : S1) := h2
  have e : ∀ p, sigmaP x₁ p = sigmaP x₀ (turnP (-(θ : S1)) p) := fun p => by
    rw [hθ]; conv_lhs => rw [← vsub_vadd x₁ x₀]
    exact sigmaP_vadd _ _ _
  have e' : ∀ p, sigmaN y₁ p = sigmaN y₀ (turnN (y₁ -ᵥ y₀) p) := fun p => by
    conv_lhs => rw [← vsub_vadd y₁ y₀]
    exact sigmaN_vadd _ _ _
  have e3 : ∀ c c' ϑ : S1, (t : S1) - (ϑ + (c + c')) + c' = t + -c - ϑ := fun c c' ϑ => by abel
  unfold readGl
  simp only [twoPt, lowPt, e, e', turnP, turnN, h2, coe_glTwist_coord_change x₀ x₁ y₀ y₁ ha, hθ, sub_eq_add_neg (t : S1) (x₁ -ᵥ x₀), e3]

variable {o : WOrbitRN n} {β : ℝ → ℝ} {hβ : IsCutoff β}

/-- **`IsCR` for two choices of decorations**: the representative is rotated. -/
theorem IsCR.rot {x₀ x₁ : D.X.Dec} {y₀ y₁ : D.Y.Dec} {A : (Fin n → ℝ) → SFT.Orbit.Tgt (Fin n) →L[ℝ] SFT.Orbit.Tgt (Fin n)} {y : YD D o hβ}
    {ξ : (pairSc 2 o.δ o.δ_pos.le o.δ_mono (Option (Fin n))) 0} (h : IsCR hβ x₀ y₀ A y ξ) {θ θ' : ℝ} (hθ : (θ : S1) = x₁ -ᵥ x₀)
    (hθ' : (θ' : S1) = -(y₁ -ᵥ y₀)) : IsCR hβ x₁ y₁ A y (rotPair 2 o.δ o.δ_pos.le o.δ_mono (Option (Fin n)) θ θ' 0 ξ) := by
  have hn : ‖GluePar.coord x₁ y₁ (aBarY hβ y)‖ = ‖GluePar.coord x₀ y₀ (aBarY hβ y)‖ := by rw [GluePar.norm_coord, GluePar.norm_coord]
  have hs : ‖GluePar.coord x₀ y₀ (aBarY hβ y)‖ < 1 / 2 := by rw [GluePar.norm_coord]; exact lt_trans (gluePar_abs_lt _) (by norm_num)
  have hl : glLength (GluePar.coord x₁ y₁ (aBarY hβ y)) = glLength (GluePar.coord x₀ y₀ (aBarY hβ y)) := by rw [glLength, glLength, hn]
  have ht : (aBarY hβ y).abs ≠ 0 → (glTwist (GluePar.coord x₁ y₁ (aBarY hβ y)) : S1) = (glTwist (GluePar.coord x₀ y₀ (aBarY hβ y)) : S1) + θ - θ' := fun ha => by
    rw [coe_glTwist_coord_change x₀ x₁ y₀ y₁ ha, hθ, hθ']; abel
  refine ⟨?_, fun hr => ?_, fun u hu => ?_⟩
  · rw [rhoOp_rotPair hβ hn hs (fun ha => ht fun h0 => ha (norm_eq_zero.1 (by rw [GluePar.norm_coord, h0]))), h.rho]
  · have ha : (aBarY hβ y).abs ≠ 0 := by
      induction y using YD.ind with
      | h0 u => exact absurd hr (lt_irrefl _)
      | h1 w => exact XDot.abs_ne hβ w.2
    obtain ⟨u, v, hξ⟩ := pairMk_surjective 0 ξ
    have h1 := h.glued hr
    subst hξ
    rw [rotPair_pairMk, hl]
    have e1 : SFT.Orbit.glueZ 2 o.δ o.δ_pos.le o.δ_mono hβ (glLength (GluePar.coord x₀ y₀ (aBarY hβ y))) (glTwist (GluePar.coord x₁ y₁ (aBarY hβ y))) 0
        (pairMk 0 (fun i => shH 0 θ (u i)) fun i => shH 0 θ' (v i)) = fun i => (SFT.Orbit.modZ 2 o.δ o.δ_pos.le o.δ_mono _).π 0
          (shH 0 θ (plusRep hβ (glLength (GluePar.coord x₀ y₀ (aBarY hβ y))) (glTwist (GluePar.coord x₀ y₀ (aBarY hβ y))) (u i) (v i))) :=
      (glueZ_pairMk hβ _ _ 0 _ _).trans (funext fun i => congrArg _ (plusRep_rot hβ _ (ht ha) (u i) (v i)))
    rw [glueZ_pairMk] at h1
    rw [e1]
    exact cr_rot (m := 0) (SFT.Orbit.modZ 2 o.δ o.δ_pos.le o.δ_mono _) θ _ A (readGl_dec ha hθ (mapY hβ y)) h1
  · obtain ⟨a1, a2⟩ := h.node u hu
    obtain ⟨u', v', rfl⟩ := pairMk_surjective 0 ξ
    rw [rotPair_pairMk]
    exact ⟨cr_rot (m := 0) (SFT.Orbit.modP 2 o.δ o.δ_pos.le o.δ_mono) θ u' A (readP_dec hθ u.1.1) a1,
      cr_rot (m := 0) (SFT.Orbit.modN 2 o.δ o.δ_pos.le o.δ_mono) θ' v' A (readN_dec hθ' u.1.2.2) a2⟩

/-! ## 5. The isomorphism of the bundles -/

/-- The rotation of the representatives for the change from `(x₀, y₀)` to `(x₁, y₁)`. -/
def decRot (o : WOrbitRN n) (x₀ x₁ : D.X.Dec) (y₀ y₁ : D.Y.Dec) : ScOperator (pairSc 2 o.δ o.δ_pos.le o.δ_mono (Option (Fin n))) (pairSc 2 o.δ o.δ_pos.le o.δ_mono (Option (Fin n))) :=
  rotPair 2 o.δ o.δ_pos.le o.δ_mono (Option (Fin n)) (s1Rep (x₁ -ᵥ x₀)) (s1Rep (-(y₁ -ᵥ y₀)))

lemma decRot_decRot (x₀ x₁ : D.X.Dec) (y₀ y₁ : D.Y.Dec) (m : ℕ) (x : (pairSc 2 o.δ o.δ_pos.le o.δ_mono (Option (Fin n))) m) :
    decRot o x₁ x₀ y₁ y₀ m (decRot o x₀ x₁ y₀ y₁ m x) = x :=
  rotPair_rotPair (by rw [coe_s1Rep, coe_s1Rep, neg_vsub_eq_vsub_rev]) (by rw [coe_s1Rep, coe_s1Rep, neg_vsub_eq_vsub_rev, neg_neg]) m x

/-- `π̂` for the two parameters of a point of `Y`. -/
lemma rhoOp_decRot (x₀ x₁ : D.X.Dec) (y₀ y₁ : D.Y.Dec) (y : YD D o hβ) (ξ : (pairSc 2 o.δ o.δ_pos.le o.δ_mono (Option (Fin n))) 0) :
    rhoOp 2 o.δ o.δ_pos.le o.δ_mono hβ (aD hβ x₁ y₁ y) 0 (decRot o x₀ x₁ y₀ y₁ 0 ξ) =
      decRot o x₀ x₁ y₀ y₁ 0 (rhoOp 2 o.δ o.δ_pos.le o.δ_mono hβ (aD hβ x₀ y₀ y) 0 ξ) := by
  refine rhoOp_rotPair hβ (by rw [coe_aD, coe_aD, GluePar.norm_coord, GluePar.norm_coord]) (disc_lt_half _) (fun ha => ?_) 0 ξ
  rw [coe_aD, coe_aD, coe_glTwist_coord_change x₀ x₁ y₀ y₁ (fun h0 => ha (norm_eq_zero.1 (by rw [coe_aD, GluePar.norm_coord, h0]))), coe_s1Rep, coe_s1Rep]
  abel

/-- **The map `𝓔_{(x₀, y₀)} → 𝓔_{(x₁, y₁)}`**, `(y, ⊕̂_a ξ) ↦ (y, ⊕̂_{a₁}(rot ξ))`. -/
def decMap (x₀ x₁ : D.X.Dec) (y₀ y₁ : D.Y.Dec) (e : ETot hβ x₀ y₀ o) : ETot hβ x₁ y₁ o := ptE (Eproj hβ x₀ y₀ o e) (decRot o x₀ x₁ y₀ y₁ 0 (repE e))

@[simp] lemma Eproj_decMap (x₀ x₁ : D.X.Dec) (y₀ y₁ : D.Y.Dec) (e : ETot hβ x₀ y₀ o) :
    Eproj hβ x₁ y₁ o (decMap x₀ x₁ y₀ y₁ e) = Eproj hβ x₀ y₀ o e := rfl

/-- The map does not depend on the choice of `ξ`. -/
theorem decMap_ptE (x₀ x₁ : D.X.Dec) (y₀ y₁ : D.Y.Dec) (y : YD D o hβ) (ξ : (pairSc 2 o.δ o.δ_pos.le o.δ_mono (Option (Fin n))) 0) :
    decMap x₀ x₁ y₀ y₁ (ptE y ξ : ETot hβ x₀ y₀ o) = ptE y (decRot o x₀ x₁ y₀ y₁ 0 ξ) := by
  refine Subtype.ext (Prod.ext rfl ?_)
  change hatPlus hβ (aD hβ x₁ y₁ y, decRot o x₀ x₁ y₀ y₁ 0 (repE (ptE y ξ))) = hatPlus hβ (aD hβ x₁ y₁ y, decRot o x₀ x₁ y₀ y₁ 0 ξ)
  rw [repE_ptE, ← rhoOp_decRot, hatPlus_rhoOp]

/-- The maps for `(x₀, y₀), (x₁, y₁)` and `(x₁, y₁), (x₀, y₀)` are inverse to each other. -/
theorem decMap_decMap (x₀ x₁ : D.X.Dec) (y₀ y₁ : D.Y.Dec) (e : ETot hβ x₀ y₀ o) : decMap x₁ x₀ y₁ y₀ (decMap x₀ x₁ y₀ y₁ e) = e := by
  conv_lhs => rw [← ptE_repE e]
  rw [decMap_ptE, decMap_ptE, decRot_decRot, ptE_repE]

/-- **It is a strong bundle map** over the identity of `Y`; with `decMap_decMap`, a strong bundle isomorphism. -/
theorem isStrongBundleMapOn_decMap (x₀ x₁ : D.X.Dec) (y₀ y₁ : D.Y.Dec) :
    IsStrongBundleMapOn (EBun hβ x₀ y₀ o) (EBun hβ x₁ y₁ o) id (decMap x₀ x₁ y₀ y₁) univ := by
  have h1 := isStrongBundleMapOn_fam Metric.isOpen_ball zeroD (T := fun _ : ℂ => decRot o x₀ x₁ y₀ y₁) fun m => isScFam_const _ _ _
  let r : glDisc → glDisc := fun a => ⟨cis ((x₀ -ᵥ x₁) + (y₀ -ᵥ y₁)) * a, mem_ball_zero_iff.2 (by rw [norm_mul, norm_cis, one_mul]; exact mem_ball_zero_iff.1 a.2)⟩
  have h2 := isStrongBundleMapOn_base Metric.isOpen_ball zeroD Metric.isOpen_ball zeroD (pairSc 2 o.δ o.δ_pos.le o.δ_mono (Option (Fin n))) (r := r)
    (ρ := fun a : ℂ => cis ((x₀ -ᵥ x₁) + (y₀ -ᵥ y₁)) * a) (contDiff_const.mul contDiff_id).contDiffOn fun _ => rfl
  have hr : ∀ y : YD D o hβ, r (aD hβ x₀ y₀ y) = aD hβ x₁ y₁ y := fun y => Subtype.ext (GluePar.chart_change x₀ x₁ y₀ y₁ (aBarY hβ y)).symm
  have h3 := (h2.comp (h1.comp (isStrongBundleMapOn_repE (hβ := hβ) (x₀ := x₀) (y₀ := y₀) (o := o)) (mapsTo_univ _ _)) (mapsTo_univ _ _)).congr
    (f' := aD hβ x₁ y₁) (Φ' := fun e => ((aD hβ x₁ y₁ (Eproj hβ x₀ y₀ o e), decRot o x₀ x₁ y₀ y₁ 0 (repE e)) : TrivTot glDisc _))
    (fun y _ => hr y) (fun e _ => Prod.ext (hr _) rfl)
  have h4 := isStrongBundleMapOn_to_pullTriv Metric.isOpen_ball zeroD _ (isScSmoothMap_aD hβ x₁ y₁) (k := fun e => decRot o x₀ x₁ y₀ y₁ 0 (repE e)) h3
  exact ((isStrongBundleMapOn_ptE (hβ := hβ) (x₀ := x₁) (y₀ := y₁) (o := o)).comp h4 (mapsTo_univ _ _)).congr (fun _ _ => rfl) fun _ _ => rfl

/-! ## 6. The section -/

/-- **The isomorphism maps `∂̄` to `∂̄`**, at every point with a principal part. -/
theorem IsCR.decMap_dbarY {x₀ x₁ : D.X.Dec} {y₀ y₁ : D.Y.Dec} {A : (Fin n → ℝ) → SFT.Orbit.Tgt (Fin n) →L[ℝ] SFT.Orbit.Tgt (Fin n)} {y : YD D o hβ}
    {ξ : (pairSc 2 o.δ o.δ_pos.le o.δ_mono (Option (Fin n))) 0} (h : IsCR hβ x₀ y₀ A y ξ) :
    decMap x₀ x₁ y₀ y₁ (dbarY hβ x₀ y₀ A y) = dbarY hβ x₁ y₁ A y := by
  rw [dbarY, dbarY, h.crY_eq, decMap_ptE, (h.rot (x₁ := x₁) (y₁ := y₁) (coe_s1Rep _) (coe_s1Rep _)).crY_eq]
  rfl

end Dec

section Orbit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n n' : ℕ}
  {H : StableHamiltonian E Q n'} {J : H.CompatibleJ} {P : PeriodicOrbit E Q} {γ : EmbeddedLoop E Q}
  (c : OrbitChart E (γ.1 : S1 → Q) (Fin n)) (hi : Injective (c.Φ ∘ γ.1)) {δ : ℕ → ℝ} (h0 : 0 < δ 0) (hmono : StrictMono δ)
  {A : (Fin n → ℝ) → SFT.Orbit.Tgt (Fin n) →L[ℝ] SFT.Orbit.Tgt (Fin n)} (hA : ContDiff ℝ ∞ A)
  (hP : IsReebOrbit H P) (hγ : γ ∈ P.reps) (hE : c.Extends J A) {β : ℝ → ℝ} (hβ : IsCutoff β) {D : DiskPair} (x₀ x₁ : D.X.Dec) (y₀ y₁ : D.Y.Dec)

include hP hγ hE hA

/-- **`(𝓔, ∂̄)` does not depend on the decorations**: the strong bundle isomorphism `decMap` over the identity of `Y` maps `∂̄` to `∂̄`. -/
theorem decMap_dbarY (y : YD D (orbitRN P c hi h0 hmono) hβ) : decMap x₀ x₁ y₀ y₁ (dbarY hβ x₀ y₀ A y) = dbarY hβ x₁ y₁ A y :=
  (isCR_crY c hi h0 hmono hA hP hγ hE hβ x₀ y₀ y).decMap_dbarY

end Orbit

end SFT.Filler
