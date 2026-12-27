import SFT.Orbit.StraightenMap
import SFT.Building.EndSpaces

/-!
# Exchange of the two ends of an interface

The setting is that of Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Definitions 3.3–3.20.  The reflection
`R(a, u) = (-a, u)` of `ℝ × ℝᴺ`, the exchange of the two disks and the reversal of the periodic orbit are a symmetry of the model of one interface.

* `o.rev`: **the reversed orbit** `{t ↦ γ(-t)}` with the same `T`, `k` and the same weights; `D.swap = (D_y ⊔ D_x, (y, x))`.
* `flipSc`: the sc-operator `(h^x, h^y) ↦ (R h^y(-s, -t), R h^x(-s, -t))`.
* **`swapZD : Z_D(γ̄) → Z_{D.swap}(γ̄.rev)`**, `(ũ^x, [x̂, ŷ], ũ^y) ↦ (R ∘ ũ^y, [ŷ, x̂], R ∘ ũ^x)`, is sc-smooth (`isScSmoothMap_swapZD`)
  and preserves `c^y - c^x`, hence the set `V` and the modulus of the gluing parameter.
* **`swapYD : Y_D(γ̄) → Y_{D.swap}(γ̄.rev)`**, `(0, u) ↦ (0, swapZD u)`, `(r, (a, w)) ↦ (r, (a, φ(r) ∗ (R ∘ w)))`, is sc-smooth (`isScSmoothMap_swapYD`) and
  **`swapYD (⊕̄(r, u)) = ⊕̄(r, swapZD u)`** (`swapYD_glueBar`).  The last formula uses `β(s) + β(-s) = 1`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology MeasureTheory
open scoped ContDiff Manifold
open Polyfold Polyfold.MPolyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck

noncomputable section

namespace SFT

open PointedDisk DiskPair

/-! ## 1. The reversed orbit, the exchanged pair, the reflection of the target -/

section Rev

/-- The loop `t ↦ γ(-t)`. -/
def revLoop {Q : Type*} (γ : S1 → Q) : S1 → Q := fun t => γ (-t)

@[simp] lemma revLoop_apply {Q : Type*} (γ : S1 → Q) (t : S1) : revLoop γ t = γ (-t) := rfl

@[simp] lemma revLoop_revLoop {Q : Type*} (γ : S1 → Q) : revLoop (revLoop γ) = γ := funext fun t => by simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {Q : Type*}
  [TopologicalSpace Q] [ChartedSpace H Q]

lemma IsLoopEmbedding.rev {γ : S1 → Q} (hγ : IsLoopEmbedding I γ) : IsLoopEmbedding I (revLoop γ) := by
  have e : (fun t : ℝ => revLoop γ (t : S1)) = (fun t : ℝ => γ t) ∘ fun t : ℝ => -t := by
    funext t; simp
  refine ⟨by rw [e]; exact hγ.smooth.comp contDiff_neg.contMDiff, fun a b h => neg_injective (hγ.inj h), fun t h0 => ?_⟩
  rw [e] at h0
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) t (-ContinuousLinearMap.id ℝ ℝ) := (hasFDerivAt_id (𝕜 := ℝ) t).neg.hasMFDerivAt
  have h2 := (hγ.smooth.mdifferentiable (by simp) (-t)).hasMFDerivAt
  have h3 := (h2.comp t h1).mfderiv
  rw [h0] at h3
  refine hγ.immersion (-t) (ContinuousLinearMap.ext fun v => ?_)
  have h4 := DFunLike.congr_fun h3 (-v : ℝ)
  change _ = mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ t) (-t) (-(-v : ℝ)) at h4
  rw [neg_neg] at h4
  exact h4.symm

/-- **The reversed periodic orbit**: the loops `t ↦ γ(-t)`, with the same period, covering number and weights. -/
def WeightedOrbit.rev (o : WeightedOrbit I Q) : WeightedOrbit I Q where
  cls := revLoop '' o.cls
  T := o.T
  k := o.k
  exists_rep := by
    obtain ⟨γ, hγ⟩ := o.nonempty_cls
    refine ⟨revLoop γ, (o.isLoopEmbedding hγ).rev, ?_⟩
    rw [(o.spec hγ).2, ← range_comp]
    refine ((Equiv.neg S1).surjective.range_comp (revLoop ∘ shiftLoop γ)).symm.trans (congrArg range (funext fun θ => funext fun t => ?_))
    change γ (-t + -θ) = γ (-(t + θ))
    rw [neg_add]
  T_pos := o.T_pos
  one_le_k := o.one_le_k
  δ := o.δ
  δ_pos := o.δ_pos
  δ_mono := o.δ_mono

lemma WeightedOrbit.rev_mem {o : WeightedOrbit I Q} {γ : S1 → Q} (h : γ ∈ o.cls) : revLoop γ ∈ o.rev.cls := mem_image_of_mem _ h

lemma WeightedOrbit.mem_rev_iff {o : WeightedOrbit I Q} {γ : S1 → Q} : revLoop γ ∈ o.rev.cls ↔ γ ∈ o.cls :=
  ⟨fun ⟨γ', h, e⟩ => by rwa [← revLoop_revLoop γ, ← e, revLoop_revLoop], rev_mem⟩

/-- Reversing twice gives the orbit. -/
lemma WeightedOrbit.rev_rev (o : WeightedOrbit I Q) : o.rev.rev = o := by
  have e : o.rev.rev.cls = o.cls := by
    change revLoop '' (revLoop '' o.cls) = o.cls
    rw [← image_comp, show (revLoop ∘ revLoop : (S1 → Q) → S1 → Q) = id from funext revLoop_revLoop, image_id]
  obtain ⟨⟨cls, T, k, h1, h2, h3⟩, δ, h4, h5⟩ := o
  change WeightedOrbit.mk (EmbeddedOrbit.mk _ T k _ h2 h3) δ h4 h5 = _
  congr 2

/-- The disk pair with the two disks exchanged. -/
abbrev DiskPair.swap (D : DiskPair) : DiskPair := ⟨D.Y, D.X⟩

variable {N : ℕ}

/-- **The reflection** `R(a, u) = (-a, u)` of `ℝ × ℝᴺ`. -/
def reflT (w : Tgt N) : Tgt N := (-w.1, w.2)

@[simp] lemma reflT_reflT (w : Tgt N) : reflT (reflT w) = w := Prod.ext (neg_neg _) rfl

lemma reflT_add (v w : Tgt N) : reflT (v + w) = reflT v + reflT w := Prod.ext (neg_add _ _) rfl

lemma reflT_smul (c : ℝ) (w : Tgt N) : reflT (c • w) = c • reflT w := Prod.ext (by change -(c * w.1) = c * -w.1; ring) rfl

lemma reflT_zero : reflT (0 : Tgt N) = 0 := Prod.ext neg_zero rfl

lemma crd_reflT (i : Option (Fin N)) (w : Tgt N) : crd i (reflT w) = (if i = none then -1 else 1) * crd i w := by
  cases i with
  | none => change -w.1 = _ * w.1; simp
  | some i => change w.2 i = _ * w.2 i; simp

lemma continuous_crd (i : Option (Fin N)) : Continuous (crd i : Tgt N → ℝ) := by
  cases i with
  | none => exact continuous_fst
  | some i => exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_snd

end Rev

/-! ## 2. The exchange of the two half-cylinders -/

section Flip

/-- The representative of the reflection of a function of class `H^{k,d}`. -/
lemma repC_reflH {k : ℕ} (hk : 2 ≤ k) {d : ℝ} {hd : 0 ≤ d} (u : H k hd) (s : ℝ) (x : S1) :
    repC hk (Neck.reflH 0 0 u) (s, x) = repC hk u (-s, -x) := by
  obtain ⟨t, rfl⟩ := coeCircle_surj x
  rw [← AddCircle.coe_neg, repC_coe, repC_coe]
  set g := gwIsoQ_repH (inclH hd hd hk le_rfl u) with hg
  have hper := gwIsoQ_repH_per (inclH hd hd hk le_rfl u)
  have h1 := Neck.val_reflH 0 0 u
  have h2 := (Neck.measurePreserving_rfT 0 0).quasiMeasurePreserving.ae_eq_comp (gwIsoQ_repH_ae (inclH hd hd hk le_rfl u))
  have h3 : (H.val (inclH hd hd hk le_rfl (Neck.reflH 0 0 u)) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => g (-x.1, -x.2) := by
    refine h1.trans (h2.trans (Eventually.of_forall fun x => ?_))
    obtain ⟨n, hn⟩ := Neck.rot_int' 0 x.2
    simp only [comp, Neck.rfT, zero_sub]
    rw [hn, gwIsoQ_rep_perInt hper, zero_sub]
  have h4 : Continuous fun x : ℝ × ℝ => g (-x.1, -x.2) := (gwIsoQ_repH_continuous _).comp (by fun_prop)
  refine congrFun (gwIsoQ_repH_eq h4 (fun s t => ?_) h3) (s, t)
  have h5 : g (-s, -(t + 1) + 1) = g (-s, -(t + 1)) := hper (-s) (-(t + 1))
  change g (-s, -(t + 1)) = g (-s, -t)
  rw [← h5, neg_add, neg_add_cancel_right]

variable {N : ℕ}

lemma flipP_mem {k : ℕ} {hk : 2 ≤ k} {d : ℝ} {hd : 0 ≤ d} {v : HalfN → Tgt N} (hv : v ∈ halfMapsV N (Iic 0) hd hk) :
    (fun p : HalfP => reflT (v (flipNP.symm p))) ∈ halfMapsV N (Ici 0) hd hk := fun i => by
  obtain ⟨u, hu⟩ := hv i
  have e : (fun p : HalfP => crd i (reflT (v (flipNP.symm p)))) = (if i = none then (-1 : ℝ) else 1) • fun p : HalfP => crd i (v (flipNP.symm p)) :=
    funext fun p => crd_reflT i _
  rw [e]
  refine Submodule.smul_mem _ _ ⟨Neck.reflH 0 0 u, funext fun p => ?_⟩
  rw [restrC_apply, repC_reflH]
  exact congrFun hu (flipNP.symm p)

lemma flipN_mem {k : ℕ} {hk : 2 ≤ k} {d : ℝ} {hd : 0 ≤ d} {v : HalfP → Tgt N} (hv : v ∈ halfMapsV N (Ici 0) hd hk) :
    (fun p : HalfN => reflT (v (flipNP p))) ∈ halfMapsV N (Iic 0) hd hk := fun i => by
  obtain ⟨u, hu⟩ := hv i
  have e : (fun p : HalfN => crd i (reflT (v (flipNP p)))) = (if i = none then (-1 : ℝ) else 1) • fun p : HalfN => crd i (v (flipNP p)) :=
    funext fun p => crd_reflT i _
  rw [e]
  refine Submodule.smul_mem _ _ ⟨Neck.reflH 0 0 u, funext fun p => ?_⟩
  rw [restrC_apply, repC_reflH]
  exact congrFun hu (flipNP p)

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

lemma valP_smul_sc (c : ℝ) (w : (orbitSc N δ h0 hmono) 0) (p : HalfP) : valP (c • w) p = c • valP w p := crd_ext fun i => by
  rw [crd_smul]
  simp only [valP, crd_ofCrd]
  exact congrFun (congrArg Subtype.val ((fnEquiv (modP δ h0 hmono) halfPos 0 (two_le_three_add 0)).map_smul c (w i).1)) p

lemma valN_smul_sc (c : ℝ) (w : (orbitSc N δ h0 hmono) 0) (p : HalfN) : valN (c • w) p = c • valN w p := crd_ext fun i => by
  rw [crd_smul]
  simp only [valN, crd_ofCrd]
  exact congrFun (congrArg Subtype.val ((fnEquiv (modN δ h0 hmono) halfNeg 0 (two_le_three_add 0)).map_smul c (w i).2)) p

lemma exists_flip {m : ℕ} (w : (orbitSc N δ h0 hmono) m) : ∃ w' : (orbitSc N δ h0 hmono) m,
    valP w' = (fun p => reflT (valN w (flipNP.symm p))) ∧ valN w' = fun p => reflT (valP w (flipNP p)) :=
  exists_val (flipP_mem (valN_mem w)) (flipN_mem (valP_mem w))

lemma continuous_valP_at (p : HalfP) : Continuous fun w : (orbitSc N δ h0 hmono) 0 => valP w p := by
  have h : Continuous fun q : (orbitSc N δ h0 hmono) 0 × HalfP => valP q.1 q.2 := continuous_valP_uncurry
  exact h.along_fst

lemma continuous_valN_at (p : HalfN) : Continuous fun w : (orbitSc N δ h0 hmono) 0 => valN w p := by
  have h : Continuous fun q : (orbitSc N δ h0 hmono) 0 × HalfN => valN q.1 q.2 := continuous_valN_uncurry
  exact h.along_fst

/-- The coordinates of the values are continuous functionals. -/
def evPL (p : HalfP) (i : Option (Fin N)) : (orbitSc N δ h0 hmono) 0 →L[ℝ] ℝ where
  toFun w := crd i (valP w p)
  map_add' w w' := (congrArg (crd i) (valP_add_sc w w' p)).trans (crd_add i _ _)
  map_smul' c w := (congrArg (crd i) (valP_smul_sc c w p)).trans (crd_smul i _ _)
  cont := (continuous_crd i).comp (continuous_valP_at p)

/-- The coordinates of the values are continuous functionals. -/
def evNL (p : HalfN) (i : Option (Fin N)) : (orbitSc N δ h0 hmono) 0 →L[ℝ] ℝ where
  toFun w := crd i (valN w p)
  map_add' w w' := (congrArg (crd i) (valN_add_sc w w' p)).trans (crd_add i _ _)
  map_smul' c w := (congrArg (crd i) (valN_smul_sc c w p)).trans (crd_smul i _ _)
  cont := (continuous_crd i).comp (continuous_valN_at p)

theorem exists_flipSc : ∃ F : ScOperator (orbitSc N δ h0 hmono) (orbitSc N δ h0 hmono), ∀ w : (orbitSc N δ h0 hmono) 0,
    (∀ p, valP (F 0 w) p = reflT (valN w (flipNP.symm p))) ∧ ∀ p, valN (F 0 w) p = reflT (valP w (flipNP p)) := by
  choose f hf hf' using fun w : (orbitSc N δ h0 hmono) 0 => exists_flip w
  let T₀ : (orbitSc N δ h0 hmono) 0 →ₗ[ℝ] (orbitSc N δ h0 hmono) 0 :=
    { toFun := f
      map_add' := fun w w' => val_ext
        (funext fun p => by rw [valP_add_sc, hf, hf, hf]; simp only [valN_add_sc, reflT_add])
        (funext fun p => by rw [valN_add_sc, hf', hf', hf']; simp only [valP_add_sc, reflT_add])
      map_smul' := fun c w => val_ext
        (funext fun p => by rw [RingHom.id_apply, valP_smul_sc, hf, hf]; simp only [valN_smul_sc, reflT_smul])
        (funext fun p => by rw [RingHom.id_apply, valN_smul_sc, hf', hf']; simp only [valP_smul_sc, reflT_smul]) }
  suffices H : ∃ T : ScOperator (orbitSc N δ h0 hmono) (orbitSc N δ h0 hmono), ∀ w, T 0 w = T₀ w by
    obtain ⟨T, hT⟩ := H
    refine ⟨T, fun w => ⟨fun p => ?_, fun p => ?_⟩⟩
    · rw [hT]; exact congrFun (hf w) p
    · rw [hT]; exact congrFun (hf' w) p
  refine exists_scOperator_of_level T₀ (fun q : (HalfP ⊕ HalfN) × Option (Fin N) => Sum.elim (fun p => evPL p q.2) (fun p => evNL p q.2) q.1)
    (fun x h => val_ext (funext fun p => crd_ext fun i => ?_) (funext fun p => crd_ext fun i => ?_)) (fun q => ?_) fun m x => ?_
  · exact (h (Sum.inl p, i)).trans (map_zero (evPL (N := N) (δ := δ) (h0 := h0) (hmono := hmono) p i)).symm
  · exact (h (Sum.inr p, i)).trans (map_zero (evNL (N := N) (δ := δ) (h0 := h0) (hmono := hmono) p i)).symm
  · obtain ⟨p | p, i⟩ := q
    · have e : (fun x => evPL p i (T₀ x)) = fun x => (if i = none then (-1 : ℝ) else 1) * evNL (flipNP.symm p) i x := funext fun x => by
        change crd i (valP (f x) p) = _ * crd i (valN x (flipNP.symm p))
        rw [hf, crd_reflT]
      exact (continuous_const.mul (evNL (flipNP.symm p) i).continuous).congr fun x => (congrFun e x).symm
    · have e : (fun x => evNL p i (T₀ x)) = fun x => (if i = none then (-1 : ℝ) else 1) * evPL (flipNP p) i x := funext fun x => by
        change crd i (valN (f x) p) = _ * crd i (valP x (flipNP p))
        rw [hf', crd_reflT]
      exact (continuous_const.mul (evPL (flipNP p) i).continuous).congr fun x => (congrFun e x).symm
  · obtain ⟨y, h1, h2⟩ := exists_flip x
    refine ⟨y, val_ext ?_ ?_⟩
    · change _ = valP (f _)
      rw [valP_toBase, h1, hf, valN_toBase]
    · change _ = valN (f _)
      rw [valN_toBase, h2, hf', valP_toBase]

variable (N δ h0 hmono) in
/-- **The exchange of the two half-cylinders** `(h^x, h^y) ↦ (R h^y(-s, -t), R h^x(-s, -t))`. -/
def flipSc : ScOperator (orbitSc N δ h0 hmono) (orbitSc N δ h0 hmono) := exists_flipSc.choose

lemma valP_flipSc (w : (orbitSc N δ h0 hmono) 0) (p : HalfP) : valP (flipSc N δ h0 hmono 0 w) p = reflT (valN w (flipNP.symm p)) :=
  (exists_flipSc.choose_spec w).1 p

lemma valN_flipSc (w : (orbitSc N δ h0 hmono) 0) (p : HalfN) : valN (flipSc N δ h0 hmono 0 w) p = reflT (valP w (flipNP p)) :=
  (exists_flipSc.choose_spec w).2 p

end Flip

/-! ## 3. The exchange on `Z_D` -/

section ZDswap

variable {N : ℕ} {D : DiskPair} {o : WOrbitRN N}

/-- `[x̂, ŷ] ↦ [ŷ, x̂]`. -/
def swapAng : D.Angle → D.swap.Angle := Quotient.lift (s := D.angleSetoid) (fun p => ang (D := D.swap) p.2 p.1) (by
  rintro p _ ⟨θ, rfl⟩
  have h := ang_vadd (D := D.swap) (-θ) p.2 p.1
  rw [neg_neg] at h
  exact h.symm)

lemma swapAng_ang (x : D.X.Dec) (y : D.Y.Dec) : swapAng (ang x y) = ang (D := D.swap) y x := rfl

lemma swapAng_swapAng (α : D.Angle) : swapAng (swapAng α) = α := by
  induction α using Angle.ind with | h x y => rfl

/-- `(ũ^x, [x̂, ŷ], ũ^y) ↦ (R ∘ ũ^y, [ŷ, x̂], R ∘ ũ^x)`. -/
def swapT (u : Triple D (RN N)) : Triple D.swap (RN N) := (fun z => reflT (u.2.2 z), swapAng u.2.1, fun z => reflT (u.1 z))

lemma swapT_swapT (u : Triple D (RN N)) : swapT (swapT u) = u :=
  Prod.ext (funext fun _ => reflT_reflT _) (Prod.ext (swapAng_swapAng _) (funext fun _ => reflT_reflT _))

variable (o) in
/-- The exchange in the parameters: `(c^x, c^y, m, ϑ, h) ↦ (-c^y, -c^x, -m - kϑ, ϑ, flip h)`. -/
def swapPar (p : (zdSc o) 0) : (zdSc o.rev) 0 :=
  ((-p.1.2.1, -p.1.1, -p.1.2.2.1 - o.k * p.1.2.2.2, p.1.2.2.2), flipSc N o.δ o.δ_pos.le o.δ_mono 0 p.2)

lemma isScSmoothMap_swapPar : (scPolyfold (zdSc o)).IsScSmoothMap (scPolyfold (zdSc o.rev)) (swapPar o) := by
  refine isScSmoothOn_sc_pair ?_ (IsScSmoothOn.comp (isScSmoothMap_op (flipSc N o.δ o.δ_pos.le o.δ_mono)) isScSmoothMap_sc_snd (mapsTo_univ _ _))
  have h : ContDiff ℝ ∞ (fun p : W4 => ((-p.2.1, -p.1, -p.2.2.1 - o.k * p.2.2.2, p.2.2.2) : W4)) := by fun_prop
  exact IsScSmoothOn.comp (isScSmoothOn_const_const isOpen_univ h.contDiffOn) isScSmoothMap_sc_fst (mapsTo_univ _ _)

variable {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls) (x₀ : D.X.Dec) (y₀ : D.Y.Dec)

lemma coe_natMul_circle (k : ℕ) (t : ℝ) : (((k : ℝ) * t : ℝ) : S1) = k • (t : S1) := by
  rw [← nsmul_eq_mul]; exact AddCircle.coe_nsmul (p := (1 : ℝ))

/-- **The formula in the parameters.** -/
theorem swapT_zdLift (p : (zdSc o) 0) :
    (zdLift (D := D.swap) (o := o.rev) (WeightedOrbit.rev_mem hγ₀) y₀ x₀ (swapPar o p)).1 = swapT (zdLift hγ₀ x₀ y₀ p).1 := by
  refine Prod.ext (funext fun z => ?_) (Prod.ext ?_ (funext fun z => ?_))
  · obtain ⟨q, rfl⟩ := (sigmaP (D := D.swap.X) y₀).surjective z
    rw [zdLift_fst]
    have e : sigmaP (D := D.swap.X) y₀ q = sigmaN (D := D.Y) y₀ (flipNP.symm q) := by
      rw [sigmaN_apply, Homeomorph.apply_symm_apply]
    change _ = reflT ((zdLift hγ₀ x₀ y₀ p).1.2.2 _)
    rw [e, zdLift_snd, reflT_add]
    refine congrArg₂ (· + ·) (Prod.ext ?_ ?_) (valP_flipSc p.2 q)
    · change o.T * q.1.1 + -p.1.2.1 = -(o.T * -q.1.1 + p.1.2.1); ring
    · change γ₀ (-(o.k • q.2 + ((-p.1.2.2.1 - o.k * p.1.2.2.2 : ℝ) : S1))) = γ₀ (o.k • -q.2 + _ + _)
      rw [AddCircle.coe_sub, AddCircle.coe_neg, coe_natMul_circle, smul_neg]
      congr 1; abel
  · change ang (D := D.swap) y₀ ((-(p.1.2.2.2 : S1)) +ᵥ x₀) = ang (D := D.swap) ((-(p.1.2.2.2 : S1)) +ᵥ y₀) x₀
    exact (ang_vadd_left (D := D.swap) _ _ _).symm
  · obtain ⟨q, rfl⟩ := (sigmaN (D := D.swap.Y) x₀).surjective z
    rw [zdLift_snd]
    have e : sigmaN (D := D.swap.Y) x₀ q = sigmaP (D := D.X) x₀ (flipNP q) := rfl
    change _ = reflT ((zdLift hγ₀ x₀ y₀ p).1.1 _)
    rw [e, zdLift_fst, reflT_add]
    refine congrArg₂ (· + ·) (Prod.ext ?_ ?_) (valN_flipSc p.2 q)
    · change o.T * q.1.1 + -p.1.1 = -(o.T * -q.1.1 + p.1.1); ring
    · change γ₀ (-(o.k • q.2 + ((-p.1.2.2.1 - o.k * p.1.2.2.2 : ℝ) : S1) + o.k • (p.1.2.2.2 : S1))) = γ₀ (o.k • -q.2 + _)
      rw [AddCircle.coe_sub, AddCircle.coe_neg, coe_natMul_circle, smul_neg]
      congr 1; abel

/-- **The exchange of the two ends** `Z_D(γ̄) → Z_{D.swap}(γ̄.rev)`, `(ũ^x, [x̂, ŷ], ũ^y) ↦ (R ∘ ũ^y, [ŷ, x̂], R ∘ ũ^x)`. -/
def swapZD (u : ZD D o) : ZD D.swap o.rev := ⟨swapT u.1, by
  obtain ⟨p, rfl⟩ := zdLift_surjective (D := D) o.nonempty_cls.some_mem (Classical.arbitrary _) (Classical.arbitrary _) u
  rw [← swapT_zdLift]
  exact Subtype.property _⟩

lemma swapZD_zdLift (p : (zdSc o) 0) : swapZD (zdLift hγ₀ x₀ y₀ p) =
    zdLift (D := D.swap) (o := o.rev) (WeightedOrbit.rev_mem hγ₀) y₀ x₀ (swapPar o p) := Subtype.ext (swapT_zdLift hγ₀ x₀ y₀ p).symm

/-- **The exchange is sc-smooth.** -/
theorem isScSmoothMap_swapZD : (zdPolyfold D o).IsScSmoothMap (zdPolyfold D.swap o.rev) swapZD := by
  obtain ⟨γ₀, hγ₀⟩ := o.nonempty_cls
  refine IsScSmoothOn.of_locally isOpen_univ fun u _ => ?_
  obtain ⟨U, κ, hu, hκ, h⟩ := exists_zdLift_section hγ₀ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) u
  have h1 := isScSmoothMap_zdLift (D := D.swap) (o := o.rev) (WeightedOrbit.rev_mem hγ₀) (Classical.arbitrary D.Y.Dec) (Classical.arbitrary D.X.Dec)
  have h2 := IsScSmoothOn.comp h1 (isScSmoothMap_swapPar (o := o)) (mapsTo_univ _ _)
  refine ⟨U, hκ.isOpen, hu, subset_univ _, (IsScSmoothOn.comp h2 hκ (mapsTo_univ _ _)).congr fun z hz => ?_⟩
  conv_rhs => rw [← h z hz]
  exact (swapZD_zdLift hγ₀ _ _ _).symm

/-- `c^y - c^x` is preserved. -/
theorem zdC_swapZD (u : ZD D o) : zdC (swapZD u) = zdC u := by
  obtain ⟨p, rfl⟩ := zdLift_surjective (D := D) o.nonempty_cls.some_mem (Classical.arbitrary _) (Classical.arbitrary _) u
  rw [swapZD_zdLift, zdC_zdLift, zdC_zdLift]
  change -p.1.1 - -p.1.2.1 = _
  ring

/-- The exchange on `[0,1) × Z_D`. -/
def swapI (q : Ico (0 : ℝ) 1 × ZD D o) : Ico (0 : ℝ) 1 × ZD D.swap o.rev := (q.1, swapZD q.2)

lemma swapI_mem_vSet {q : Ico (0 : ℝ) 1 × ZD D o} : swapI q ∈ vSet D.swap o.rev ↔ q ∈ vSet D o := by
  change ((q.1 : ℝ), zdC (swapZD q.2)) ∈ lengthDomain o.T ↔ _
  rw [zdC_swapZD]; exact Iff.rfl

lemma swapI_mem_vPos {q : Ico (0 : ℝ) 1 × ZD D o} : swapI q ∈ vPos D.swap o.rev ↔ q ∈ vPos D o := and_congr swapI_mem_vSet Iff.rfl

theorem isScSmoothMap_swapI : (izPolyfold D o).IsScSmoothMap (izPolyfold D.swap o.rev) swapI :=
  IsScSmoothOn.prodMk (isScSmoothMap_fst _ _) (IsScSmoothOn.comp isScSmoothMap_swapZD (isScSmoothMap_snd _ _) (mapsTo_univ _ _))

end ZDswap

/-! ## 4. The exchange on `Y` -/

section YDswap

variable {N : ℕ} {D : DiskPair} {o : WOrbitRN N} {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- `r·[x̂, ŷ] ↦ r·[ŷ, x̂]`. -/
def swapGl : D.GluePar → D.swap.GluePar := Quotient.lift (s := D.gluePairSetoid) (fun p => GluePar.mk p.1 (swapAng p.2)) (by
  rintro ⟨r, α⟩ ⟨r', α'⟩ ⟨h1, h2⟩
  exact GluePar.mk_eq_mk.2 ⟨h1, h2.imp id fun h => congrArg swapAng h⟩)

lemma swapGl_mk (r : Ico (0 : ℝ) (1 / 4)) (α : D.Angle) : swapGl (GluePar.mk r α) = GluePar.mk r (swapAng α) := rfl

@[simp] lemma abs_swapGl (a : D.GluePar) : (swapGl a).abs = a.abs := by
  induction a using GluePar.ind with | h r α => rfl

lemma mem_Z_swapGl {a : D.GluePar} {z : D.swap.X.Pt × D.swap.Y.Pt} : z ∈ Z (swapGl a) ↔ ((z.2, z.1) : D.X.Pt × D.Y.Pt) ∈ Z a := by
  induction a using GluePar.ind with | h r α =>
  induction α using Angle.ind with | h x y =>
  refine and_congr_right fun _ => ?_
  change (D.Y.h y z.1 : ℂ) * D.X.h x z.2 = _ ↔ (D.X.h x z.2 : ℂ) * D.Y.h y z.1 = _
  rw [mul_comm]

theorem aBar_swapI {q : Ico (0 : ℝ) 1 × ZD D o} (hq : q ∈ vSet D o) : aBar (swapI q) = swapGl (aBar q) := by
  rw [aBar_of_mem hq, aBar_of_mem (swapI_mem_vSet.2 hq), swapGl_mk]
  refine GluePar.mk_eq_mk.2 ⟨Subtype.ext ?_, Or.inr rfl⟩
  change orbitRho o.T q.1 (zdC (swapZD q.2)) = _
  rw [zdC_swapZD]

lemma heightX_swap (z : D.Y.Punct) : heightX (D := D.swap) z = -heightY z := by
  obtain ⟨p, rfl⟩ := (sigmaN (Classical.arbitrary D.Y.Dec)).surjective z
  rw [heightY_sigmaN]
  exact heightX_sigmaP (D := D.swap) (Classical.arbitrary D.Y.Dec) (flipNP p)

lemma heightY_swap (z : D.X.Punct) : heightY (D := D.swap) z = -heightX z := by
  obtain ⟨p, rfl⟩ := (sigmaP (Classical.arbitrary D.X.Dec)).surjective z
  have h := heightY_sigmaN (D := D.swap) (Classical.arbitrary D.X.Dec) (flipNP.symm p)
  have e : sigmaN (Classical.arbitrary D.X.Dec) (flipNP.symm p) = sigmaP (Classical.arbitrary D.X.Dec) p := by
    rw [sigmaN_apply, Homeomorph.apply_symm_apply]
  rw [heightX_sigmaP, ← e]; exact h

lemma heightY_eq {a : D.GluePar} (ha : a.abs ≠ 0) {z : D.X.Pt × D.Y.Pt} (hz : z ∈ Z a) :
    heightY ⟨z.2, (ne_pt_of_mem_Z hz).2⟩ = heightX ⟨z.1, (ne_pt_of_mem_Z hz).1⟩ - expProfile a.abs := by
  obtain ⟨p, hp, rfl⟩ := (mem_Z_iff_coord (Classical.arbitrary _) (Classical.arbitrary _) ha).1 hz
  exact (heightY_sigmaN _ _).trans (congrArg (· - _) (heightX_sigmaP _ p).symm)

include hβ in
/-- **The glued map of the exchanged element**: `φ(r) ∗ (R ∘ w)`, `w` the glued map of the element. -/
theorem gluedFun_swapI {q : Ico (0 : ℝ) 1 × ZD D o} (hq : q ∈ vPos D o) {z : D.swap.X.Pt × D.swap.Y.Pt} (hz : z ∈ Z (swapGl (aBar q))) :
    gluedFun β (swapI q) z = tShift (expProfile q.1) (reflT (gluedFun β q (z.2, z.1))) := by
  have hz' : ((z.2, z.1) : D.X.Pt × D.Y.Pt) ∈ Z (aBar q) := mem_Z_swapGl.1 hz
  have h1 := heightY_eq (abs_aBar_ne hq) hz'
  have hne := ne_pt_of_mem_Z hz'
  have e1 := heightX_swap (D := D) ⟨z.1, hne.2⟩
  have e2 := heightY_swap (D := D) ⟨z.2, hne.1⟩
  have h2 := hβ.symm (heightX (D := D) ⟨z.2, hne.1⟩ - expProfile (aBar q).abs / 2)
  change heightY (D := D) ⟨z.1, hne.2⟩ = heightX (D := D) ⟨z.2, hne.1⟩ - _ at h1
  have e3 : -heightY (D := D) ⟨z.1, hne.2⟩ - expProfile (aBar q).abs / 2 = -(heightX (D := D) ⟨z.2, hne.1⟩ - expProfile (aBar q).abs / 2) := by
    rw [h1]; ring
  have l1 : gluedFun β (swapI q) z = β (-heightY (D := D) ⟨z.1, hne.2⟩ - expProfile (aBar q).abs / 2) • reflT (q.2.1.2.2 ⟨z.1, hne.2⟩) +
      β (heightX (D := D) ⟨z.2, hne.1⟩ - expProfile (aBar q).abs / 2) • tShift (expProfile q.1) (reflT (q.2.1.1 ⟨z.2, hne.1⟩)) := by
    rw [gluedFun, aBar_swapI hq.1, glueFun, dif_pos hz, abs_swapGl]
    refine congrArg₂ (· + ·) (congrArg (fun c => β (c - _) • _) e1) (congrArg (fun c => β (c - _) • _) ?_)
    exact (congrArg Neg.neg e2).trans (neg_neg _)
  have l2 : gluedFun β q (z.2, z.1) = β (heightX (D := D) ⟨z.2, hne.1⟩ - expProfile (aBar q).abs / 2) • q.2.1.1 ⟨z.2, hne.1⟩ +
      β (-heightY (D := D) ⟨z.1, hne.2⟩ - expProfile (aBar q).abs / 2) • tShift (expProfile q.1) (q.2.1.2.2 ⟨z.1, hne.2⟩) := by
    rw [gluedFun, glueFun, dif_pos hz']
  rw [l1, l2, e3]
  generalize β (-(heightX (D := D) ⟨z.2, hne.1⟩ - expProfile (aBar q).abs / 2)) = b at h2 ⊢
  generalize β (heightX (D := D) ⟨z.2, hne.1⟩ - expProfile (aBar q).abs / 2) = b' at h2 ⊢
  generalize q.2.1.1 ⟨z.2, hne.1⟩ = v
  generalize q.2.1.2.2 ⟨z.1, hne.2⟩ = w
  refine Prod.ext ?_ (add_comm _ _)
  change b * -w.1 + b' * (-v.1 + expProfile q.1) = -(b' * v.1 + b * (w.1 + expProfile q.1)) + expProfile q.1
  linear_combination expProfile q.1 * h2

/-- **The exchange of the two ends on `Y`**; see `swapYD_node`, `swapYD_glued`. -/
def swapYD (y : YD D o hβ) : YD D.swap o.rev hβ :=
  glueBar hβ (swapI (corHY hβ o.nonempty_cls.some_mem (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) y))

/-- `⊕̄(r, swapZD u)` depends on `⊕̄(r, u)` only. -/
lemma glueBar_swapI_congr {q q' : Ico (0 : ℝ) 1 × ZD D o} (hq : q ∈ vSet D o) (hq' : q' ∈ vSet D o) (h : glueBar hβ q = glueBar hβ q') :
    glueBar hβ (swapI q) = glueBar hβ (swapI q') := by
  have hr : q.1 = q'.1 := by rw [← rBarY_glueBar hβ q, h, rBarY_glueBar]
  rcases q.1.2.1.eq_or_lt with h0 | h0
  · rw [glueBar_node hβ h0.symm, glueBar_node hβ (hr ▸ h0.symm)] at h
    rw [show q = q' from Prod.ext hr (YD.node_injective hβ h)]
  · have h0' : 0 < (q'.1 : ℝ) := hr ▸ h0
    have hp : q ∈ vPos D o := ⟨hq, h0⟩
    have hp' : q' ∈ vPos D o := ⟨hq', h0'⟩
    have hs := swapI_mem_vPos.2 hp
    have hs' := swapI_mem_vPos.2 hp'
    rw [glueBar_glued hβ h0, glueBar_glued hβ h0'] at h
    have h1 : gluedPt hβ q = gluedPt hβ q' := congrArg Prod.snd (YD.glued_injective hβ h)
    have ha : aBar q = aBar q' := by rw [← par_gluedPt hβ hp, h1, par_gluedPt hβ hp']
    have hw : gluedFun β q = gluedFun β q' := by rw [← map_gluedPt hβ hp, h1, map_gluedPt hβ hp']
    have ha' : aBar (swapI q) = aBar (swapI q') := by rw [aBar_swapI hq, aBar_swapI hq', ha]
    rw [glueBar_glued hβ (show 0 < ((swapI q).1 : ℝ) from h0), glueBar_glued hβ (show 0 < ((swapI q').1 : ℝ) from h0')]
    refine congrArg (YD.glued hβ) (Prod.ext (congrArg posPart hr) (XDot.ext' hβ ?_ ?_))
    · change XDot.par hβ (gluedPt hβ _) = XDot.par hβ (gluedPt hβ _)
      rw [par_gluedPt hβ hs, par_gluedPt hβ hs', ha']
    · change XDot.map hβ (gluedPt hβ _) = XDot.map hβ (gluedPt hβ _)
      rw [map_gluedPt hβ hs, map_gluedPt hβ hs']
      funext z
      by_cases hz : z ∈ Z (aBar (swapI q))
      · have hz1 : z ∈ Z (swapGl (aBar q)) := aBar_swapI hq ▸ hz
        rw [gluedFun_swapI hβ hp hz1, gluedFun_swapI hβ hp' (ha ▸ hz1), hw, hr]
      · rw [gluedFun_of_notMem _ hz, gluedFun_of_notMem _ (ha' ▸ hz)]

/-- **`swapYD (⊕̄(r, u)) = ⊕̄(r, swapZD u)`** on `V`. -/
theorem swapYD_glueBar {q : Ico (0 : ℝ) 1 × ZD D o} (hq : q ∈ vSet D o) : swapYD hβ (glueBar hβ q) = glueBar hβ (swapI q) := by
  have h := corHY_mem hβ o.nonempty_cls.some_mem (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) (glueBar hβ q)
  exact glueBar_swapI_congr hβ h.1 hq h.2

@[simp] theorem swapYD_node (u : ZD D o) : swapYD hβ (YD.node hβ u) = YD.node hβ (swapZD u) := by
  have h := swapYD_glueBar hβ (zero_mem_vSet (D := D) (o := o) (r := ⟨0, le_rfl, one_pos⟩) rfl u)
  rwa [glueBar_node hβ rfl, glueBar_node hβ rfl] at h

/-- For `r > 0`: `swapYD (r, (a, w)) = (r, (a, φ(r) ∗ (R ∘ w)))`, where the two disks are exchanged. -/
theorem swapYD_glued (z : XD D o hβ) : ∃ z' : XD D.swap o.rev hβ, swapYD hβ (YD.glued hβ z) = YD.glued hβ z' ∧ z'.1 = z.1 ∧
    XDot.par hβ z'.2 = swapGl (XDot.par hβ z.2) ∧ ∀ p ∈ Z (swapGl (XDot.par hβ z.2)),
      XDot.map hβ z'.2 p = tShift (expProfile z.1) (reflT (XDot.map hβ z.2 (p.2, p.1))) := by
  obtain ⟨h1, h2⟩ := corHY_mem hβ o.nonempty_cls.some_mem (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) (YD.glued hβ z)
  change _ = _ at h2
  have h5 : swapYD hβ (YD.glued hβ z) = glueBar hβ (swapI (corHY hβ o.nonempty_cls.some_mem (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) (YD.glued hβ z))) := rfl
  rw [h5]
  generalize corHY hβ o.nonempty_cls.some_mem (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) (YD.glued hβ z) = q at h1 h2 ⊢
  have h0 : 0 < (q.1 : ℝ) := (glueBar_mem_range_glued_iff hβ q).1 (h2 ▸ mem_range_self z)
  have hp : q ∈ vPos D o := ⟨h1, h0⟩
  have hs := swapI_mem_vPos.2 hp
  rw [glueBar_glued hβ h0] at h2
  have h3 : gluePos hβ q = z := YD.glued_injective hβ h2
  have hr : (q.1 : ℝ) = z.1 := by rw [← h3]; exact (coe_posPart h0).symm
  have ha : aBar q = XDot.par hβ z.2 := by rw [← h3]; exact (par_gluedPt hβ hp).symm
  have hw : gluedFun β q = XDot.map hβ z.2 := by rw [← h3]; exact (map_gluedPt hβ hp).symm
  refine ⟨gluePos hβ (swapI q), glueBar_glued hβ h0, Subtype.ext ((coe_posPart (r := q.1) h0).trans hr), ?_, fun p h => ?_⟩
  · refine (par_gluedPt hβ hs).trans ?_
    rw [aBar_swapI h1, ha]
  · refine (congrFun (map_gluedPt hβ hs) p).trans ?_
    rw [gluedFun_swapI hβ hp (ha ▸ h), hw, hr]

/-- **The exchange `Y_D(γ̄) → Y_{D.swap}(γ̄.rev)` is sc-smooth.** -/
theorem isScSmoothMap_swapYD : (yPolyfold D o hβ).IsScSmoothMap (yPolyfold D.swap o.rev hβ) (swapYD hβ) :=
  (isScSmoothMap_yd_iff hβ).2 ((IsScSmoothOn.comp (isScSmoothOn_glueBar hβ) (isScSmoothMap_swapI.mono isOpen_vSet (subset_univ _))
    fun _ hq => swapI_mem_vSet.2 hq).congr fun _ hq => (swapYD_glueBar hβ hq).symm)

end YDswap

end SFT
