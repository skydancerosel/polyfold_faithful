import SFT.Orientation.SurfaceCompare
import SFT.Building.CylRegularRepIso

/-!
# The orientation of an operator on a surface and isomorphisms of surfaces

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8 (the orientations are invariant under isomorphisms); Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §15 and §18.3.

`e : X → Y` is an isomorphism of noded surfaces which respects the punctures, the nodal pairs and the weights. `D = ∂̄ + A` and `D' = ∂̄ + A'` are operators on `X` and `Y` which correspond to each other under `e`.

* `EndExchange.Glued.mapσ`: maps between two systems whose ends are indexed by different sets.
* `Along e B B' A A'`: the bundles and the terms of order zero correspond to each other. `Along.secI`, `Along.formI`: the isomorphisms of the sections and of the forms; `Along.crF_iso`.
* `Along.pullFrame`, `Along.pullEndCut`, `Along.pullFrames`, `Along.pullCuts`: frames and cut-off functions on `Y`, composed with `e`.
* **`IsSurfOr.iso`**: the isomorphism takes the orientation of `D` for the order `l` of the punctures to the orientation of `D'` for the order `e(l)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold.CylinderSobolev
open SFT.Fredholm (SmLoop)

noncomputable section

namespace SFT.Orientation

/-! ## 1. Systems with different index sets -/

namespace EndExchange

variable {ι ι' : Type*} [DecidableEq ι] [DecidableEq ι'] {E F G H : Type*} {P R : ι → Type*} {P₁ R₁ : ι' → Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [∀ i, NormedAddCommGroup (P i)] [∀ i, NormedSpace ℝ (P i)] [∀ i, CompleteSpace (P i)] [∀ i, NormedAddCommGroup (R i)] [∀ i, NormedSpace ℝ (R i)] [∀ i, CompleteSpace (R i)]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [∀ i, NormedAddCommGroup (P₁ i)] [∀ i, NormedSpace ℝ (P₁ i)] [∀ i, CompleteSpace (P₁ i)] [∀ i, NormedAddCommGroup (R₁ i)] [∀ i, NormedSpace ℝ (R₁ i)] [∀ i, CompleteSpace (R₁ i)]
  {D : EndExchange ι E F P R} {𝔬 : D.Start} {D₁ : EndExchange ι' G H P₁ R₁} {𝔬₁ : D₁.Start} (σ : ι ≃ ι') {B : E ≃L[ℝ] G} {B' : F ≃L[ℝ] H} {b : ∀ i, P i ≃L[ℝ] P₁ (σ i)} {b' : ∀ i, R i ≃L[ℝ] R₁ (σ i)}

/-- **Maps between two systems** whose ends correspond to each other under `σ`; see `Glued.map` for the case of the same index set. -/
theorem Glued.mapσ (hT : ∀ s s', s.map σ.toEmbedding = s' → Near B B' (D.T s) (D₁.T s')) (hU : ∀ i, Near (b i) (b' i) (D.U i) (D₁.U (σ i))) (hZ : ∀ i, Near (b i) (b' i) (D.Z i) (D₁.Z (σ i)))
    (hc : glue (hT ∅ ∅ (Finset.map_empty _)) 𝔬.c = 𝔬₁.c) (hu : ∀ i, glue (hU i) (𝔬.u i) = 𝔬₁.u (σ i)) (hz : ∀ i, glue (hZ i) (𝔬.z i) = 𝔬₁.z (σ i))
    (hA : ∀ s s' i (hi : i ∉ s) (e : insert i s = s') t t' (ht : s.map σ.toEmbedding = t) (ht' : s'.map σ.toEmbedding = t') (hi' : σ i ∉ t) (e' : insert (σ i) t = t') (q : Or (prodOp (D.T s) (D.U i))),
      glue ((D.cpt s s' i hi e).near.trans ((hT s' t' ht').sum (hZ i))) q = glue (((hT s t ht).sum (hU i)).trans (D₁.cpt t t' (σ i) hi' e').near) q)
    {l : List ι} : ∀ {s : Finset ι} {r : Or (D.T s)} (t : Finset ι') (ht : s.map σ.toEmbedding = t), Glued 𝔬 l s r → Glued 𝔬₁ (l.map σ) t (glue (hT s t ht) r) := by
  induction l with
  | nil =>
    rintro s r t ht ⟨rfl, rfl⟩
    obtain rfl : ∅ = t := (Finset.map_empty _).symm.trans ht
    exact ⟨rfl, hc.symm⟩
  | cons i l ih =>
    rintro s r t ht ⟨s₀, hi, e, r', h, h1⟩
    have hi' : σ i ∉ s₀.map σ.toEmbedding := fun h' => hi (by simpa using h')
    have e' : insert (σ i) (s₀.map σ.toEmbedding) = t := by rw [← ht, ← e, Finset.map_insert]; rfl
    refine ⟨s₀.map σ.toEmbedding, hi', e', _, ih _ rfl h, ?_⟩
    have par_eq : Even (par (D₁.U (σ i)) + par (D.U i)) := (hU i).even_par
    have k := hA s₀ s i hi e _ t rfl ht hi' e' (sumRay r' (𝔬.u i))
    rw [← glue_glue (D.cpt s₀ s i hi e).near ((hT s t ht).sum (hZ i)), ← glue_glue ((hT s₀ _ rfl).sum (hU i)) (D₁.cpt _ t (σ i) hi' e').near, glue_sum (hT s₀ _ rfl) (hU i), hu] at k
    rw [spliceOr, ← k, sgn_congr par_eq, ← glue_sgn]
    change glue ((hT s t ht).sum (hZ i)) (spliceOr (D.cpt s₀ s i hi e) r' (𝔬.u i)) = _
    rw [h1, glue_sum (hT s t ht) (hZ i), hz]

end EndExchange

/-! ## 2. Sections and forms -/

open EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame

variable {X Y : NodedSurface} {e : X.Iso Y} {W : EndSystem X} {W' : EndSystem Y} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {B' : W'.EndBundle F}
  {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {A' : Y.S → F →L[ℝ] E2 →L[ℝ] F} {ℓ m : ℕ}

variable (e B B' A A') in
/-- **The bundles and the terms of order zero correspond to each other** under `e`, off the points with weights. -/
structure Along : Prop where
  compat : CompatOn e W W'
  P : ∀ y ∉ W.pts, B.P y = B'.P (e.φ y)
  K : ∀ y ∉ W.pts, B.K y = B'.K (e.φ y)
  A : ∀ y ∉ W.pts, ∀ v w, A y v w = A' (e.φ y) v (e.D y w)

namespace Along

variable (a : Along e B B' A A') (hB : B.IsMatched) (hB' : B'.IsMatched) (hℓ : 2 ≤ ℓ)

include a in
lemma notMem {y : X.S} (hy : y ∉ W.pts) : e.φ y ∉ W'.pts := fun h => hy ((a.compat.pts y).2 h)

include a in
theorem exists_secI (m : ℕ) : ∃ S : (sec hB ℓ hℓ) m ≃L[ℝ] (sec hB' ℓ hℓ) m, ∀ v y, sev hB' hℓ m (e.φ y) (S v) = sev hB hℓ m y v :=
  CylEnd.exists_equiv (fun y => sev hB hℓ m y) (fun y => sev hB' hℓ m (e.φ y)) (fun _ _ h => sev_inj hB h) (fun x x' h => sev_inj hB' fun y => by
      obtain ⟨y, rfl⟩ := e.surjective y; exact h y)
    (fun v => by
      have h0 : (fun y => sev hB hℓ m (e.symm.φ y) v) ∈ B'.secs ℓ hℓ m := by
        refine (a.compat.mem_secs_iff a.P).1 ?_
        simp only [e.symm_φ_apply]; exact sev_mem hB v
      obtain ⟨w, hw⟩ := exists_sec hB' h0
      exact ⟨w, fun y => by rw [hw, e.symm_φ_apply]⟩)
    fun v => by
      obtain ⟨w, hw⟩ := exists_sec hB ((a.compat.mem_secs_iff a.P).2 (sev_mem hB' v))
      exact ⟨w, hw⟩

/-- **`s ↦ s ∘ e⁻¹`** on the sections. -/
def secI (m : ℕ) : (sec hB ℓ hℓ) m ≃L[ℝ] (sec hB' ℓ hℓ) m := (a.exists_secI hB hB' hℓ m).choose

lemma secI_apply (v : (sec hB ℓ hℓ) m) (y : X.S) : sev hB' hℓ m (e.φ y) (a.secI hB hB' hℓ m v) = sev hB hℓ m y v := (a.exists_secI hB hB' hℓ m).choose_spec v y

include a in
theorem exists_formI (m : ℕ) : ∃ T : (B.sp ℓ hℓ) m ≃L[ℝ] (B'.sp ℓ hℓ) m, ∀ x y v, B'.ev hℓ m (e.φ y) (T x) (e.D y v) = B.ev hℓ m y x v := by
  have hK' : ∀ y ∉ W'.pts, B'.K y = B.K (e.symm.φ y) := fun y hy => by
    rw [a.K _ fun h1 => hy ((a.compat.symm.pts y).2 h1), e.φ_symm_apply]
  obtain ⟨T, hT⟩ := CylEnd.exists_equiv (E := (B.sp ℓ hℓ) m) (E' := (B'.sp ℓ hℓ) m) (V := E2 →L[ℝ] F) (Y := X.S) (fun y => B.ev hℓ m y) (fun y => ContinuousLinearMap.precomp F (e.D y) ∘L B'.ev hℓ m (e.φ y))
    (fun _ _ h => B.ev_inj h)
    (fun x x' h => B'.ev_inj fun y => by
      obtain ⟨y, rfl⟩ := e.surjective y
      refine ContinuousLinearMap.ext fun v => ?_
      rw [← e.D_apply_symm y v]
      exact congrArg (fun L : E2 →L[ℝ] F => L (e.symm.D (e.φ y) v)) (h y))
    (fun x => by
      obtain ⟨v, hv⟩ := B'.exists_form (hℓ := hℓ) (a.compat.mem_forms a.K (B.ev_mem_forms x))
      exact ⟨v, fun y => ContinuousLinearMap.ext fun w => (congrArg (fun L : E2 →L[ℝ] F => L _) (hv (e.φ y))).trans (pushForm_φ e _ y w)⟩)
    fun x => by
      obtain ⟨v, hv⟩ := B.exists_form (hℓ := hℓ) (a.compat.symm.mem_forms hK' (B'.ev_mem_forms x))
      refine ⟨v, fun y => ContinuousLinearMap.ext fun w => ?_⟩
      have h1 := pushForm_φ e.symm (fun y => B'.ev hℓ m y x) (e.φ y) (e.D y w)
      rw [e.symm_φ_apply, e.D_symm_apply] at h1
      exact (congrArg (fun L : E2 →L[ℝ] F => L w) (hv y)).trans h1
  exact ⟨T, fun x y v => congrArg (fun L : E2 →L[ℝ] F => L v) (hT x y)⟩

/-- **`ξ ↦ ξ ∘ Te⁻¹`** on the forms. -/
def formI (m : ℕ) : (B.sp ℓ hℓ) m ≃L[ℝ] (B'.sp ℓ hℓ) m := (a.exists_formI hℓ m).choose

lemma formI_apply (x : (B.sp ℓ hℓ) m) (y : X.S) (v : E2) : B'.ev hℓ m (e.φ y) (a.formI hℓ m x) (e.D y v) = B.ev hℓ m y x v := (a.exists_formI hℓ m).choose_spec x y v

include a in
/-- Forms on `Y` are determined by the values on the vectors `Te v`. -/
lemma form_ext {ξ η : (B'.sp ℓ hℓ) m} (h : ∀ y ∉ W.pts, ∀ v, B'.ev hℓ m (e.φ y) ξ (e.D y v) = B'.ev hℓ m (e.φ y) η (e.D y v)) : ξ = η := BunMap.ev_ext fun y hy v => by
  obtain ⟨y, rfl⟩ := e.surjective y
  rw [← e.D_apply_symm y v]; exact h y (fun h1 => hy ((a.compat.pts y).1 h1)) _

include a in
lemma sec_ext {v w : (sec hB' ℓ hℓ) m} (h : ∀ y ∉ W.pts, sev hB' hℓ m (e.φ y) v = sev hB' hℓ m (e.φ y) w) : v = w := BunMap.sev_ext fun y hy => by
  obtain ⟨y, rfl⟩ := e.surjective y
  exact h y fun h1 => hy ((a.compat.pts y).1 h1)

/-- **The operators correspond to each other.** -/
theorem crF_iso (hA : B.IsZeroOrder A) (hA' : B'.IsZeroOrder A') (hE hE') (v) :
    (crF m hB' hℓ hA' hE').1 (a.secI hB hB' (hℓ.trans (Nat.le_succ ℓ)) m v) = a.formI hℓ m ((crF m hB hℓ hA hE).1 v) := a.form_ext hℓ fun y hy w => by
  rw [formI_apply, crF_apply, crF_apply]
  exact (a.compat.cr_comp a.P a.K a.A (fun y _ => (a.secI_apply hB hB' _ v y).symm) (fun hy => mdiff_of_maps (by omega) (sev_mem hB' _).1 hy) w).symm

theorem near_crF (hA : B.IsZeroOrder A) (hA' : B'.IsZeroOrder A') (hE hE') : Near (a.secI hB hB' (hℓ.trans (Nat.le_succ ℓ)) m) (a.formI hℓ m) (crF m hB hℓ hA hE) (crF m hB' hℓ hA' hE') :=
  near_of_eq (a.crF_iso hB hB' hℓ hA hA' hE hE')

/-- **The complex orientations correspond to each other.** -/
theorem glue_surfCx (h : IsCxMatched B) (h' : IsCxMatched B') (hA : B.IsZeroOrder A) (hA' : B'.IsZeroOrder A') (hE hE') (hZ : ZeroEnds B A) (hZ' : ZeroEnds B' A') :
    glue (a.near_crF (m := m) hB hB' hℓ hA hA' hE hE') (surfCx m hB hℓ h hA hE hZ) = surfCx m hB' hℓ h' hA' hE' hZ' :=
  glue_cplxOr _ _ _ _ _ _ _ (fun v => a.sec_ext hB' _ fun y hy => by
    change sev hB' _ m (e.φ y) (a.secI hB hB' _ m ((BunMap.J h).secMap m hB hB _ v)) = sev hB' _ m (e.φ y) ((BunMap.J h').secMap m hB' hB' _ (a.secI hB hB' _ m v))
    rw [secI_apply, BunMap.secMap_apply, BunMap.secMap_apply, secI_apply]
    exact congrArg (fun L : F →L[ℝ] F => L _) (a.K y hy)) fun v => a.form_ext hℓ fun y hy w => by
    change B'.ev hℓ m (e.φ y) (a.formI hℓ m ((BunMap.J h).formMap m hℓ v)) (e.D y w) = B'.ev hℓ m (e.φ y) ((BunMap.J h').formMap m hℓ (a.formI hℓ m v)) (e.D y w)
    rw [formI_apply, BunMap.formMap_apply, BunMap.formMap_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, formI_apply]
    exact congrArg (fun L : F →L[ℝ] F => L _) (a.K y hy)

/-! ## 3. Frames and cut-off functions at one puncture -/

section One

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- `Te (∂_s) = ∂_s`. -/
lemma D_ds {φ : OpenPartialHomeomorph Y.S ℂ} {x' : Y.S} (hφ : Y.IsHolChart φ x') {y : X.S} (hy : e.φ y ∈ φ.source) : e.D y (X.ds (e.chart φ) y) = Y.ds φ (e.φ y) := e.D_vec hφ hy _

include a in
lemma zoOf_comp {φ : OpenPartialHomeomorph Y.S ℂ} {x' : Y.S} (hφ : Y.IsHolChart φ x') {Λ : Y.S → V →L[ℝ] F} {Λ' : Y.S → F →L[ℝ] V} {y : X.S} (hy : y ∉ W.pts) (hs : e.φ y ∈ φ.source) (hΛ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, V →L[ℝ] F) Λ (e.φ y)) :
    zoOf B A (e.chart φ) (fun y => Λ (e.φ y)) (fun y => Λ' (e.φ y)) y = zoOf B' A' φ Λ Λ' (e.φ y) := by
  have h1 : X.d (fun y => Λ (e.φ y)) y = (Y.d Λ (e.φ y)).comp (e.D y) := e.d_comp hΛ
  have h2 : ContinuousLinearMap.apply ℝ F (X.ds (e.chart φ) y) ∘L A y = ContinuousLinearMap.apply ℝ F (Y.ds φ (e.φ y)) ∘L A' (e.φ y) := ContinuousLinearMap.ext fun v => by
    rw [← D_ds hφ hs]; exact a.A y hy v _
  rw [zoOf, zoOf, h1, h2, a.P y hy, a.K y hy, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, e.D_J, D_ds hφ hs]

variable (Φ : B'.Frame V A') {x : X.S} (hx : e.φ x = Φ.x) (hW : x ∈ W.pts) (hU : Φ.x ∈ Φ.U)

/-- **The frame composed with `e`.** -/
def pullFrame : B.Frame V A where
  φ := e.chart Φ.φ
  x := x
  hφ := NodedSurface.IsHolChart.comp_iso e (hx ▸ Φ.hφ)
  U := e.φ ⁻¹' Φ.U
  isOpen := Φ.isOpen.preimage e.φ.continuous
  sub y hy := by rw [e.chart_source]; exact Φ.sub hy
  pt y hy h := e.φ.injective ((Φ.pt _ hy ((a.compat.pts y).1 h)).trans hx.symm)
  off := Or.inl hW
  J₀ := Φ.J₀
  S := Φ.S
  symm := Φ.symm
  smooth_S := Φ.smooth_S
  gap k μ hμ := by rw [a.compat.w k x hW, hx]; exact Φ.gap k μ hμ
  Λ y := Φ.Λ (e.φ y)
  Λ' y := Φ.Λ' (e.φ y)
  smooth y hy h := (Φ.smooth _ hy (a.notMem h)).comp y e.φ.contMDiff.contMDiffAt
  smooth' y hy h := (Φ.smooth' _ hy (a.notMem h)).comp y e.φ.contMDiff.contMDiffAt
  bdd _ := by simp only [e.φ_polar]; exact Φ.bdd (hx ▸ (a.compat.pts x).1 hW)
  bdd' _ := by simp only [e.φ_polar]; exact Φ.bdd' (hx ▸ (a.compat.pts x).1 hW)
  inv y hy h := Φ.inv _ hy (a.notMem h)
  proj y hy h v := by rw [a.P y h]; exact Φ.proj _ hy (a.notMem h) v
  cplx y hy h v := by rw [a.K y h]; exact Φ.cplx _ hy (a.notMem h) v
  rest _ k m := by
    have hφ : X.IsHolChart (e.chart Φ.φ) x := NodedSurface.IsHolChart.comp_iso e (hx ▸ Φ.hφ)
    rw [a.compat.w m x hW, hx]
    obtain ⟨s, hs⟩ := hφ.exists_polar_mem ((EndSystem.eventually_ne_notMem (W := W) x).and (nhdsWithin_le_nhds ((Φ.isOpen.preimage e.φ.continuous).mem_nhds (show e.φ x ∈ Φ.U by rwa [hx]))))
    refine (Φ.rest (hx ▸ (a.compat.pts x).1 hW) k m).congr (s₁ := s) fun p hp => ?_
    obtain ⟨-, h1, h2⟩ := hs p hp
    rw [a.zoOf_comp Φ.hφ h1 (Φ.sub h2) ((Φ.smooth _ h2 (a.notMem h1)).mdifferentiableAt (by simp)), e.φ_polar]

include a in
/-- A cut-off function composed with `e`. -/
def pullCut {U : Set Y.S} (χ : W'.Cut U) : W.Cut (e.φ ⁻¹' U) where
  χ y := χ.χ (e.φ y)
  smooth := χ.smooth.comp e.φ.contMDiff
  supp := (tsupport_comp_subset_preimage χ.χ e.φ.continuous).trans (preimage_mono χ.supp)
  near x hx := e.φ.continuous.continuousAt.eventually (χ.near _ ((a.compat.pts x).1 hx))

lemma tsupport_pullCut {U : Set Y.S} (χ : W'.Cut U) : tsupport (a.pullCut χ).χ ⊆ e.φ ⁻¹' tsupport χ.χ := tsupport_comp_subset_preimage χ.χ e.φ.continuous

lemma mem_cyl_chart {φ : OpenPartialHomeomorph Y.S ℂ} {C : Set Y.S} {p : ℝ × ℝ} : p ∈ EndBundle.cyl X (e.chart φ) (e.φ ⁻¹' C) ↔ p ∈ EndBundle.cyl Y φ C := by
  rw [EndBundle.mem_cyl, EndBundle.mem_cyl, e.chart_target, mem_preimage, e.φ_polar]

lemma rd_chart {φ : OpenPartialHomeomorph Y.S ℂ} (g : Y.S → V) (p : ℝ × ℝ) : Frame.rd (e.chart φ) (fun y => g (e.φ y)) p = Frame.rd φ g p := by
  have h : expPolar p ∈ (e.chart φ).target ↔ expPolar p ∈ φ.target := by rw [e.chart_target]
  simp only [Frame.rd, e.φ_polar]
  by_cases hp : expPolar p ∈ φ.target
  · rw [if_pos hp, if_pos (h.2 hp)]
  · rw [if_neg hp, if_neg fun h' => hp (h.1 h')]

/-- The weights at the puncture. -/
lemma w_eq (m : ℕ) : W.w m (a.pullFrame Φ hx hW hU).x = W'.w m Φ.x := (a.compat.w m x hW).trans (by rw [hx])

/-- **The cut-off functions composed with `e`.** -/
def pullEndCut (C : Φ.EndCut) : (a.pullFrame Φ hx hW hU).EndCut where
  χ := a.pullCut C.χ
  c y := C.c (e.φ y)
  smooth_c := C.smooth_c.comp e.φ.contMDiff
  near_c x hx := e.φ.continuous.continuousAt.eventually (C.near_c _ ((a.compat.pts x).1 hx))
  sq y := C.sq _
  off y hy := by
    have h1 : C.χ.χ (e.φ y) = 0 := image_eq_zero_of_notMem_tsupport (f := fun y => C.χ.χ (e.φ y)) hy
    refine C.off _ fun h => hy ?_
    have h2 : e.φ ⁻¹' tsupport C.χ.χ ⊆ tsupport fun y => C.χ.χ (e.φ y) := by
      rw [tsupport, tsupport, show support (fun y => C.χ.χ (e.φ y)) = e.φ ⁻¹' support C.χ.χ from rfl]
      exact (e.φ.toHomeomorph.preimage_closure _).le
    exact h2 h
  at_x := by change C.c (e.φ x) = 0; rw [hx]; exact C.at_x
  ge p hp := C.ge p (mem_cyl_chart.1 ⟨hp.1, a.tsupport_pullCut C.χ hp.2⟩)

variable {Φ hx hW hU} {C : Φ.EndCut} (M : (a.pullFrame Φ hx hW hU).EndMaps (a.pullEndCut Φ hx hW hU C) hB hℓ m) (M' : Φ.EndMaps C hB' hℓ m)

lemma cc_pull (p : ℝ × ℝ) : (a.pullEndCut Φ hx hW hU C).cc p = C.cc p := by
  have h : p ∈ EndBundle.cyl X (a.pullFrame Φ hx hW hU).φ (a.pullFrame Φ hx hW hU).U ↔ p ∈ EndBundle.cyl Y Φ.φ Φ.U := mem_cyl_chart
  by_cases hp : p ∈ EndBundle.cyl Y Φ.φ Φ.U
  · rw [C.cc_mem hp, (a.pullEndCut Φ hx hW hU C).cc_mem (h.2 hp)]
    change C.c (e.φ (X.polar (e.chart Φ.φ) p)) = _
    rw [e.φ_polar]
  · rw [EndCut.cc, EndCut.cc, if_neg hp, if_neg fun h' => hp (h.1 h')]

lemma push_pull {k : ℕ} (hk : 2 ≤ k) (u : Mdl.Sp V k (W.w_pos m (a.pullFrame Φ hx hW hU).x).le) (y : X.S) :
    Φ.push C.χ.χ hk (mapE hk (.refl ℝ V) (a.w_eq Φ hx hW hU m) (W.w_pos m _).le (W'.w_pos m Φ.x).le u) (e.φ y) = (a.pullFrame Φ hx hW hU).push (a.pullEndCut Φ hx hW hU C).χ.χ hk u y := by
  rw [push, push, pval_mapE]; rfl

/-- **The exchange commutes with the isomorphism**, on the sections. -/
theorem secs_iso (v) :
    (a.secI hB hB' (hℓ.trans (Nat.le_succ ℓ)) m (M.spliceS.equiv v).1, mapE (two_le' hℓ m) (.refl ℝ V) (a.w_eq Φ hx hW hU m) (W.w_pos m _).le (W'.w_pos m Φ.x).le (M.spliceS.equiv v).2) =
      M'.spliceS.equiv (a.secI hB hB' (hℓ.trans (Nat.le_succ ℓ)) m v.1, mapE (two_le' hℓ m) (.refl ℝ V) (a.w_eq Φ hx hW hU m) (W.w_pos m _).le (W'.w_pos m Φ.x).le v.2) := by
  have hk := two_le' hℓ m
  obtain ⟨h, u⟩ := v
  refine Prod.ext (a.sec_ext hB' _ fun y hy => ?_) (Mdl.val_injective hk fun p => ?_)
  · change sev hB' _ m (e.φ y) (a.secI hB hB' _ m (M.cS h - M.eS u)) = sev hB' _ m (e.φ y) (M'.cS (a.secI hB hB' _ m h) - M'.eS (mapE hk (.refl ℝ V) _ _ _ u))
    rw [secI_apply, map_sub, map_sub, M.cS_apply, M.eS_apply, M'.cS_apply, M'.eS_apply, secI_apply, a.push_pull (hU := hU)]
    rfl
  · change Mdl.val hk (mapE hk (.refl ℝ V) _ _ _ (M.rS h + M.kS u)) p = Mdl.val hk (M'.rS (a.secI hB hB' _ m h) + M'.kS (mapE hk (.refl ℝ V) _ _ _ u)) p
    have a1 : Mdl.val hk (M.rS h + M.kS u) p = Mdl.val hk (M.rS h) p + Mdl.val hk (M.kS u) p := map_add (Mdl.valL hk p) _ _
    have a2 : Mdl.val hk (M'.rS (a.secI hB hB' _ m h) + M'.kS (mapE hk (.refl ℝ V) (a.w_eq Φ hx hW hU m) (W.w_pos m _).le (W'.w_pos m Φ.x).le u)) p = Mdl.val hk (M'.rS (a.secI hB hB' _ m h)) p + Mdl.val hk (M'.kS (mapE hk (.refl ℝ V) _ _ _ u)) p := map_add (Mdl.valL hk p) _ _
    rw [val_mapE, a1, a2, M.rS_apply, M.kS_apply, M'.rS_apply, M'.kS_apply, val_mapE, a.cc_pull, ← rd_chart (e := e)]
    simp only [secI_apply]
    rfl

include a in
lemma antiForm_pull {φ : OpenPartialHomeomorph Y.S ℂ} {x' : Y.S} (hφ : Y.IsHolChart φ x') {y : X.S} (hy : y ∉ W.pts) (hs : e.φ y ∈ φ.source) (v : F) (w : E2) :
    B.antiForm (e.chart φ) y v w = B'.antiForm φ (e.φ y) v (e.D y w) := by
  have h1 : EndBundle.lam (e.chart φ) y w = EndBundle.lam φ (e.φ y) (e.D y w) := by
    have h2 : X.dφ (e.chart φ) y w = Y.dφ φ (e.φ y) (e.D y w) := congrArg (fun T : E2 →L[ℝ] ℂ => T w) (e.mfderiv_chart (hφ.2.2 _ hs).1)
    simp only [EndBundle.lam, ContinuousLinearMap.comp_apply, h2]; rfl
  rw [antiForm_apply, antiForm_apply, h1, a.P y hy, a.K y hy]

lemma pushF_pull {k : ℕ} (hk : 2 ≤ k) (u : Mdl.Sp V k (W.w_pos m (a.pullFrame Φ hx hW hU).x).le) {y : X.S} (hy : y ∉ W.pts) (w : E2) :
    Φ.pushF C.χ.χ hk (mapE hk (.refl ℝ V) (a.w_eq Φ hx hW hU m) (W.w_pos m _).le (W'.w_pos m Φ.x).le u) (e.φ y) (e.D y w) = (a.pullFrame Φ hx hW hU).pushF (a.pullEndCut Φ hx hW hU C).χ.χ hk u y w := by
  by_cases hs : e.φ y ∈ Φ.U
  · rw [pushF, pushF, if_neg hy, if_neg (a.notMem hy), a.push_pull (hU := hU)]
    exact (a.antiForm_pull Φ.hφ hy (Φ.sub hs) _ w).symm
  · rw [Φ.pushF_off C.χ hk _ fun h => hs (C.χ.supp h), (a.pullFrame Φ hx hW hU).pushF_off (a.pullEndCut Φ hx hW hU C).χ hk _ fun h => hs (C.χ.supp (a.tsupport_pullCut C.χ h))]
    rfl

/-- **The exchange commutes with the isomorphism**, on the forms. -/
theorem forms_iso (v) :
    (a.formI hℓ m (M.spliceF.equiv v).1, mapE (two_le hℓ m) (.refl ℝ V) (a.w_eq Φ hx hW hU m) (W.w_pos m _).le (W'.w_pos m Φ.x).le (M.spliceF.equiv v).2) =
      M'.spliceF.equiv (a.formI hℓ m v.1, mapE (two_le hℓ m) (.refl ℝ V) (a.w_eq Φ hx hW hU m) (W.w_pos m _).le (W'.w_pos m Φ.x).le v.2) := by
  have hk := two_le hℓ m
  obtain ⟨h, u⟩ := v
  refine Prod.ext (a.form_ext hℓ fun y hy w => ?_) (Mdl.val_injective hk fun p => ?_)
  · change B'.ev hℓ m (e.φ y) (a.formI hℓ m (M.cF h - M.eF u)) (e.D y w) = B'.ev hℓ m (e.φ y) (M'.cF (a.formI hℓ m h) - M'.eF (mapE hk (.refl ℝ V) _ _ _ u)) (e.D y w)
    rw [formI_apply, map_sub, map_sub, M.cF_apply, M.eF_apply, M'.cF_apply, M'.eF_apply]
    simp only [_root_.sub_apply, _root_.smul_apply, formI_apply]
    rw [a.pushF_pull (hU := hU) hk u hy w]
    rfl
  · change Mdl.val hk (mapE hk (.refl ℝ V) _ _ _ (M.rF h + M.kF u)) p = Mdl.val hk (M'.rF (a.formI hℓ m h) + M'.kF (mapE hk (.refl ℝ V) _ _ _ u)) p
    have a1 : Mdl.val hk (M.rF h + M.kF u) p = Mdl.val hk (M.rF h) p + Mdl.val hk (M.kF u) p := map_add (Mdl.valL hk p) _ _
    have a2 : Mdl.val hk (M'.rF (a.formI hℓ m h) + M'.kF (mapE hk (.refl ℝ V) (a.w_eq Φ hx hW hU m) (W.w_pos m _).le (W'.w_pos m Φ.x).le u)) p = Mdl.val hk (M'.rF (a.formI hℓ m h)) p + Mdl.val hk (M'.kF (mapE hk (.refl ℝ V) _ _ _ u)) p := map_add (Mdl.valL hk p) _ _
    rw [val_mapE, a1, a2, M.rF_apply, M.kF_apply, M'.rF_apply, M'.kF_apply, val_mapE, a.cc_pull]
    by_cases hp : p ∈ EndBundle.cyl Y Φ.φ Φ.U
    · have hp' : p ∈ EndBundle.cyl X (a.pullFrame Φ hx hW hU).φ (a.pullFrame Φ hx hW hU).U := mem_cyl_chart.2 hp
      rw [Φ.rd_mem hp, (a.pullFrame Φ hx hW hU).rd_mem hp', ← e.φ_polar, ← D_ds Φ.hφ (Φ.sub (by rw [e.φ_polar]; exact hp.2)), formI_apply]
      rfl
    · have hp' : p ∉ EndBundle.cyl X (a.pullFrame Φ hx hW hU).φ (a.pullFrame Φ hx hW hU).U := fun h => hp (mem_cyl_chart.1 h)
      rw [Φ.rd_notMem (fun y hy => by rw [C.chi_zero fun h => hy (C.χ.supp h), mul_zero, zero_smul]) hp, (a.pullFrame Φ hx hW hU).rd_notMem (fun y hy => by
        rw [(a.pullEndCut Φ hx hW hU C).chi_zero fun h => hy ((a.pullEndCut Φ hx hW hU C).χ.supp h), mul_zero, zero_smul]) hp']
      rfl

end One

/-! ## 4. All punctures -/

section All

open EndSystem.EndBundle.PunctureFrames

variable {𝓕' : B'.PunctureFrames A'}

include a in
lemma mem_Γ (x : X.S) : x ∈ W.Γ ↔ e.φ x ∈ W'.Γ := a.compat.Γ x

/-- **The bijection of the punctures.** -/
def pt : W.Γ ≃ W'.Γ := e.φ.toEquiv.subtypeEquiv a.mem_Γ

lemma pt_val (x : W.Γ) : (a.pt x).1 = e.φ x.1 := rfl

variable (𝓕') in
lemma pt_at (x : W.Γ) : e.φ x.1 = (𝓕'.Φ (a.pt x)).x := (𝓕'.at_x (a.pt x)).symm

variable (𝓕') in
/-- **The frames composed with `e`.** -/
abbrev pullFrames : B.PunctureFrames A where
  V x := 𝓕'.V (a.pt x)
  Φ x := a.pullFrame (𝓕'.Φ (a.pt x)) (a.pt_at 𝓕' x) (Or.inl x.2) (𝓕'.mem (a.pt x))
  at_x _ := rfl
  mem x := by
    change e.φ x.1 ∈ (𝓕'.Φ (a.pt x)).U
    rw [a.pt_at 𝓕' x]; exact 𝓕'.mem (a.pt x)

variable {hB hB' hℓ} in
/-- **The cut-off functions composed with `e`.** -/
def pullCuts (𝒞' : Cuts 𝓕' hB' hℓ m) : Cuts (a.pullFrames 𝓕') hB hℓ m where
  χ x := a.pullCut (𝒞'.χ (a.pt x))
  one x := (congrArg (𝒞'.χ (a.pt x)).χ (a.pt_at 𝓕' x)).trans (𝒞'.one (a.pt x))
  C x := a.pullEndCut (𝓕'.Φ (a.pt x)) (a.pt_at 𝓕' x) (Or.inl x.2) (𝓕'.mem (a.pt x)) (𝒞'.C (a.pt x))
  M x := (((a.pullFrames 𝓕').Φ x).nonempty_endMaps _ hB hℓ m ((a.pullFrames 𝓕').mem_Γ x) ((a.pullFrames 𝓕').mem x)).some
  pos x y := 𝒞'.pos (a.pt x) (e.φ y)
  disj _ _ h := ((𝒞'.disj _ _ fun h' => h (a.pt.injective h')).preimage e.φ).mono (a.tsupport_pullCut _) (a.tsupport_pullCut _)

variable [DecidableEq W.Γ] [Fintype W.Γ] [DecidableEq W'.Γ] [Fintype W'.Γ]

/-- **The terms with the loops `S_x`, `x ∈ s`, correspond to each other.** -/
theorem term (𝒞' : Cuts 𝓕' hB' hℓ m) (s : Finset W.Γ) (t : Finset W'.Γ) (ht : s.map a.pt.toEmbedding = t) : Along e B B' ((a.pullCuts (hB := hB) 𝒞').term s) (𝒞'.term t) := by
  refine ⟨a.compat, a.P, a.K, fun y hy v w => ?_⟩
  have h1 : tᶜ = sᶜ.map a.pt.toEmbedding := by
    ext z
    obtain ⟨x, rfl⟩ := a.pt.surjective z
    simp [← ht]
  have h2 : ∀ x, ((a.pullFrames 𝓕').Φ x).exTerm ((a.pullCuts (hB := hB) 𝒞').χ x).χ (Mdl.zeroLoop _) y v w = (𝓕'.Φ (a.pt x)).exTerm (𝒞'.χ (a.pt x)).χ (Mdl.zeroLoop _) (e.φ y) v (e.D y w) := fun x => by
    change (𝒞'.χ (a.pt x)).χ (e.φ y) • B.antiForm (e.chart (𝓕'.Φ (a.pt x)).φ) y (((a.pullFrames 𝓕').Φ x).exCoef (Mdl.zeroLoop _) y v) w = (𝒞'.χ (a.pt x)).χ (e.φ y) • B'.antiForm (𝓕'.Φ (a.pt x)).φ (e.φ y) ((𝓕'.Φ (a.pt x)).exCoef (Mdl.zeroLoop _) (e.φ y) v) (e.D y w)
    by_cases hs : e.φ y ∈ (𝓕'.Φ (a.pt x)).U
    · rw [a.antiForm_pull (𝓕'.Φ (a.pt x)).hφ hy ((𝓕'.Φ (a.pt x)).sub hs)]
      rfl
    · have h3 : (𝒞'.χ (a.pt x)).χ (e.φ y) = 0 := image_eq_zero_of_notMem_tsupport fun h => hs ((𝒞'.χ (a.pt x)).supp h)
      rw [h3, zero_smul, zero_smul]
  simp only [Cuts.term, PunctureFrames.term, h1, Finset.sum_map, Pi.add_apply, Finset.sum_apply, _root_.add_apply, _root_.sum_apply]
  exact congrArg₂ (· + ·) (a.A y hy v w) (Finset.sum_congr rfl fun x _ => h2 x)

omit [DecidableEq W.Γ] [Fintype W.Γ] [DecidableEq W'.Γ] [Fintype W'.Γ] in
/-- **The operators of the ends** are the same, up to the names of the weights. -/
theorem near_end (m ℓ : ℕ) (hℓ : 2 ≤ ℓ) (x : W.Γ) :
    Near (mapE (two_le' hℓ m) (.refl ℝ (𝓕'.V (a.pt x))) (a.w_eq (𝓕'.Φ (a.pt x)) (a.pt_at 𝓕' x) (Or.inl x.2) (𝓕'.mem (a.pt x)) m) (W.w_pos m _).le (W'.w_pos m _).le) (mapE (two_le hℓ m) (.refl ℝ (𝓕'.V (a.pt x))) (a.w_eq (𝓕'.Φ (a.pt x)) (a.pt_at 𝓕' x) (Or.inl x.2) (𝓕'.mem (a.pt x)) m) (W.w_pos m _).le (W'.w_pos m _).le)
      (capF (capGap_frame (S := ((a.pullFrames 𝓕').Φ x).loop) m ((a.pullFrames 𝓕').Φ x).gap) (ℓ + m)) (capF (capGap_frame (S := (𝓕'.Φ (a.pt x)).loop) m (𝓕'.Φ (a.pt x)).gap) (ℓ + m)) :=
  near_mapE (two_le hℓ m) (a.w_eq (𝓕'.Φ (a.pt x)) (a.pt_at 𝓕' x) (Or.inl x.2) (𝓕'.mem (a.pt x)) m) (fun _ => rfl) (fun _ _ => rfl) _ _

omit [DecidableEq W.Γ] [Fintype W.Γ] [DecidableEq W'.Γ] [Fintype W'.Γ] in
/-- The same for the loops `0`. -/
theorem near_zero (m ℓ : ℕ) (hℓ : 2 ≤ ℓ) (x : W.Γ) :
    Near (mapE (two_le' hℓ m) (.refl ℝ (𝓕'.V (a.pt x))) (a.w_eq (𝓕'.Φ (a.pt x)) (a.pt_at 𝓕' x) (Or.inl x.2) (𝓕'.mem (a.pt x)) m) (W.w_pos m _).le (W'.w_pos m _).le) (mapE (two_le hℓ m) (.refl ℝ (𝓕'.V (a.pt x))) (a.w_eq (𝓕'.Φ (a.pt x)) (a.pt_at 𝓕' x) (Or.inl x.2) (𝓕'.mem (a.pt x)) m) (W.w_pos m _).le (W'.w_pos m _).le)
      (capF (capGap_frame (S := Mdl.zeroLoop ((a.pullFrames 𝓕').V x)) m ((a.pullFrames 𝓕').adm_zero x)) (ℓ + m)) (capF (capGap_frame (S := Mdl.zeroLoop (𝓕'.V (a.pt x))) m (𝓕'.adm_zero (a.pt x))) (ℓ + m)) :=
  near_mapE (two_le hℓ m) (a.w_eq (𝓕'.Φ (a.pt x)) (a.pt_at 𝓕' x) (Or.inl x.2) (𝓕'.mem (a.pt x)) m) (fun _ => rfl) (fun _ _ => rfl) _ _

end All

end Along

variable [DecidableEq W.Γ] [Fintype W.Γ] [DecidableEq W'.Γ] [Fintype W'.Γ] {hB : B.IsMatched} {hB' : B'.IsMatched} {hℓ : 2 ≤ ℓ} {𝓕' : B'.PunctureFrames A'}
  {hA : B.IsZeroOrder A} {hE : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B A U} {hA' : B'.IsZeroOrder A'} {hE' : ∀ x ∈ W'.pts, ∃ U, x ∈ U ∧ HasFrame B' A' U}
  {h : IsCxMatched B} {h' : IsCxMatched B'} {l : List W.Γ}

set_option maxHeartbeats 1600000 in
/-- **Isomorphisms of surfaces preserve the orientations.** `D` on `X` and `D'` on `Y` correspond to each other under `e : X → Y`; the frames on `X` are the frames on `Y`, composed with `e`, and the orientations `u_x`, `u'_{e(x)}` of the ends correspond to
each other. Then `e` takes the orientation of `D` for the order `l` of the punctures to the orientation of `D'` for the order `e(l)`. The cut-off functions are arbitrary. -/
theorem IsSurfOr.iso (a : Along e B B' A A') {𝒞 : Cuts (a.pullFrames 𝓕') hB hℓ m} (𝒞' : Cuts 𝓕' hB' hℓ m) {u : EndOrs (a.pullFrames 𝓕') m ℓ} {u' : EndOrs 𝓕' m ℓ} (hu : ∀ x, glue (a.near_end m ℓ hℓ x) (u x) = u' (a.pt x)) {r : Or (crF m hB hℓ hA hE)}
    (hr : IsSurfOr 𝒞 h hA hE u l r) : IsSurfOr 𝒞' h' hA' hE' u' (l.map a.pt) (glue (a.near_crF hB hB' hℓ hA hA' hE hE') r) := by
  let 𝒞₁ : Cuts (a.pullFrames 𝓕') hB hℓ m := a.pullCuts 𝒞'
  have hT : ∀ s t, s.map a.pt.toEmbedding = t → Near (a.secI hB hB' (hℓ.trans (Nat.le_succ ℓ)) m) (a.formI hℓ m) ((surfEx 𝒞₁ hA hE).T s) ((surfEx 𝒞' hA' hE').T t) := fun s t ht =>
    (a.term hB hB' hℓ 𝒞' s t ht).near_crF hB hB' hℓ (𝒞₁.isZeroOrder hA s) (𝒞'.isZeroOrder hA' t) (𝒞₁.hasFrame hE s) (𝒞'.hasFrame hE' t)
  have key := EndExchange.Glued.mapσ (𝔬 := surfStart 𝒞₁ h hA hE u) (𝔬₁ := surfStart 𝒞' h' hA' hE' u') a.pt hT (a.near_end m ℓ hℓ) (a.near_zero m ℓ hℓ)
    ((a.term hB hB' hℓ 𝒞' ∅ ∅ (Finset.map_empty _)).glue_surfCx hB hB' hℓ h h' (𝒞₁.isZeroOrder hA ∅) (𝒞'.isZeroOrder hA' ∅) (𝒞₁.hasFrame hE ∅) (𝒞'.hasFrame hE' ∅) 𝒞₁.zeroEnds 𝒞'.zeroEnds) hu
    (fun x => glue_mapE_zeroOr (two_le hℓ m) (a.w_eq (𝓕'.Φ (a.pt x)) (a.pt_at 𝓕' x) (Or.inl x.2) (𝓕'.mem (a.pt x)) m) (fun _ => rfl) _ _ _)
    (fun s s' x hx e₁ t t' ht ht' hi' e' q => glue_congr _ _ (fun v => a.secs_iso hB hB' hℓ (𝒞₁.M x) (𝒞'.M (a.pt x)) v) (fun v => a.forms_iso hB hB' hℓ (𝒞₁.M x) (𝒞'.M (a.pt x)) v) q)
    Finset.univ (Finset.map_univ_equiv a.pt) (hr.cuts 𝒞₁)
  have k' := (near_refl (cpt_univ 𝒞₁ hA hE)).trans (hT Finset.univ Finset.univ (Finset.map_univ_equiv a.pt))
  have k : Near (a.secI hB hB' (hℓ.trans (Nat.le_succ ℓ)) m) (a.formI hℓ m) (crF m hB hℓ hA hE) ((surfEx 𝒞' hA' hE').T Finset.univ) := k'.congr (fun _ => rfl) fun _ => rfl
  have k'' := (a.near_crF (m := m) hB hB' hℓ hA hA' hE hE').trans (near_refl (cpt_univ 𝒞' hA' hE'))
  have e1 : glue (hT Finset.univ Finset.univ (Finset.map_univ_equiv a.pt)) (SFT.Orientation.tr (cpt_univ 𝒞₁ hA hE) r) = glue k r := by
    rw [← glue_refl_eq_tr (cpt_univ 𝒞₁ hA hE)]
    exact (glue_glue _ _ k' r).trans (glue_congr k' k (fun _ => rfl) (fun _ => rfl) r)
  have e2 : SFT.Orientation.tr (cpt_univ 𝒞' hA' hE') (glue (a.near_crF hB hB' hℓ hA hA' hE hE') r) = glue k r := by
    rw [← glue_refl_eq_tr (cpt_univ 𝒞' hA' hE')]
    exact (glue_glue _ _ k'' r).trans (glue_congr k'' k (fun _ => rfl) (fun _ => rfl) r)
  exact Eq.mpr (congrArg (EndExchange.Glued _ _ _) e2) (Eq.mp (congrArg (EndExchange.Glued _ _ _) e1) key)

end SFT.Orientation
