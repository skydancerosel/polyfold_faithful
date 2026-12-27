import SFT.Orientation.FillDeriv

/-!
# The linearizations of the filled section near a building, with all necks

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lemma 18.13, §18.3, §18.4.

* `BuildingNecks f U`: the choices at all necks of a building (coefficients, trivializations, frames, cut-off functions, extensions and restrictions), with the following properties: `Df(0)` satisfies `SurfaceEnds`; along points `v_i → 0` with positive gluing parameters and with the twists of the building the
  operators in the necks satisfy `FillNecks`, the necks become infinitely long, and `Df(v_i)` is near `(1 + ∑_n Q_n)(Df(0) + ∑_n A_n)`.
* **`exists_buildingNecks`**: these data exist for every building with interfaces and nodes and every filled section, on every sufficiently small neighbourhood.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open SFT.Fredholm hiding fillLvl
open SFT.Orbit hiding Tgt

noncomputable section

namespace SFT.Filler

open SFT BuildingData BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u}
  {C : SecCoord X 𝒜 h}

/-- **The points near the building** in the coordinates around the centre: in `U`, with the twists of the building, and with positive gluing parameters at all necks. -/
def rayPts (U : Set ((KSrc X 𝒜 h) 0)) : Set ((KSrc X 𝒜 h) 1) :=
  {v | (KSrc X 𝒜 h).toBase 1 v ∈ U ∧ (∀ z, twL X 𝒜 h ((KSrc X 𝒜 h).toBase 1 v) z = 0) ∧ ∀ j, nkP v j ∈ rayP X j}

/-- The weight at the neck `j`. -/
abbrev wdN (X : ChartData δ) (j : Pr X.B) : ℝ := (endSystem δ X.hB).free.w 0 (pairPt (j, false))

theorem wdN_nonneg (T : ∀ j, PairFrameAt 𝒜 h j) (j : Pr X.B) : 0 ≤ wdN X j := ((framePairs_neck T 0).pos j).le

/-- The space of the pairs at the neck `j`. -/
abbrev mdP (T : ∀ j, PairFrameAt 𝒜 h j) (k : ℕ) (j : Pr X.B) : Type := P (finrank ℝ (SumV (GWMemoir.StdE (n - 1)))) (2 + 0 + k) (wdN_nonneg T j)

/-- The operators of the models. -/
abbrev mdD (T : ∀ j, PairFrameAt 𝒜 h j) (j : Pr X.B) := modL (J := sumCS (stdCS (n - 1))) (Mdl.bas (SumV (GWMemoir.StdE (n - 1)))) (2 + 0) (wdN_nonneg T j) (T j).S.2.1 (T j).S.2.2

/-- The cut-off operators of the models. -/
abbrev mdC (k : ℕ) (T : ∀ j, PairFrameAt 𝒜 h j) (j : Pr X.B) : ℝ → mdP T k j →L[ℝ] mdP T k j := cutE (finrank ℝ (SumV (GWMemoir.StdE (n - 1)))) (2 + 0 + k) (wdN_nonneg T j) isEndCut_endCut

instance finiteDimensional_choice {g : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} (S : ∀ j, NeckChoice C g j) (j : Pr X.B) : FiniteDimensional ℝ (kerLoops (sumCS (stdCS (n - 1))) (S j).T.S.1) := SFT.Fredholm.finiteDimensional_kerLoops (S j).T.S.2.1

/-- The operators of order zero of the models. -/
abbrev mdN {g : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} (S : ∀ j, NeckChoice C g j) (j : Pr X.B) (R : ℝ) : mdP (fun j => (S j).T) 1 j →L[ℝ] mdP (fun j => (S j).T) 0 j :=
  loc R (nN (k := 2 + 0) (hδ := wdN_nonneg (fun j => (S j).T) j) (neckMatrix_cut X.hβ) (Mdl.bas (SumV (GWMemoir.StdE (n - 1)))) (S j).T.S.2.2 ((S j).𝔏.lamF (2 + 0 + 1) (by omega) (wdN_nonneg (fun j => (S j).T) j)))

variable {g : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {S : ∀ j, NeckChoice C g j} {M : AllMaps (h := h) fun j => (S j).𝒯}

set_option maxHeartbeats 2000000 in
variable (C) in
/-- **The choices at all necks of a building**, and what they satisfy for the filled section `f` on the neighbourhood `kcen + U` of the building. -/
structure BuildingNecks (f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0) (U : Set ((KSrc X 𝒜 h) 0)) where
  /-- the section after the change of the target -/
  g : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0
  S : ∀ j, NeckChoice C g j
  M : AllMaps (h := h) fun j => (S j).𝒯
  /-- a projection to the kernel of the linear conditions -/
  Φ : ScOperator (SecSp 𝒜 h) (kerSp X 𝒜 h)
  proj : ∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k
  /-- cut-off functions, extensions and restrictions at the two ends of each neck -/
  C₁ : ∀ j, (S j).T.Φ₁.EndCut
  C₂ : ∀ j, (S j).T.Φ₂.EndCut
  T₁ : ∀ j, EndTriple (S j).T.Φ₁ (C₁ j) (mapBundle 𝒜 h).isMatched_free (le_refl 2) 0 (wdN_nonneg (fun j => (S j).T) j)
  T₂ : ∀ j, EndTriple (S j).T.Φ₂ (C₂ j) (mapBundle 𝒜 h).isMatched_free (le_refl 2) 0 (wdN_nonneg (fun j => (S j).T) j)
  Q₁ : ∀ j, EndRes (S j).T.Φ₁ (C₁ j) (le_refl 2) 0 (wdN_nonneg (fun j => (S j).T) j)
  Q₂ : ∀ j, EndRes (S j).T.Φ₂ (C₂ j) (le_refl 2) 0 (wdN_nonneg (fun j => (S j).T) j)
  off : ∀ j u, OffDiscs ((T₁ j).pairE (T₂ j) u)
  /-- the ends of `Df(0)` -/
  ends : SurfaceEnds (dF f U 0) (mdD fun j => (S j).T) (mdC 1 fun j => (S j).T)
      (fun j => secJ Φ ∘L (T₁ j).pairE (T₂ j)) (fun j => (frI 𝒜 h : ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0) ∘L (T₁ j).pairF (T₂ j)) fun j => (T₁ j).pairR (T₂ j) ∘L secRest X 𝒜 h
  /-- the necks become infinitely long -/
  len : ∀ j, Tendsto (fun v => lenK S v j) (𝓝[rayPts U] 0) atTop
  /-- the operators in the necks -/
  necks : FillNecks (dF f U 0)
    (mdD fun j => (S j).T)
    (mdN S)
    (mdC 1 fun j => (S j).T) (mdC 0 fun j => (S j).T)
    (fun j => secJ Φ ∘L (T₁ j).pairE (T₂ j)) (fun j => (frI 𝒜 h : ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0) ∘L (T₁ j).pairF (T₂ j)) (fun j => (T₁ j).pairR (T₂ j) ∘L secRest X 𝒜 h)
    (fun j => (Q₁ j).pairQ (Q₂ j) ∘L ((frI 𝒜 h).symm : ((mapBundle 𝒜 h).sp 2 le_rfl) 0 →L[ℝ] ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0)) (𝓝[rayPts U] 0) (fun v j => lenK S v j) (fun v => ordK S M v) fun v => chgK S M v
  /-- the linearization at a point near the building -/
  near : Tendsto (fun v => ‖dF f U v - fillLim (dF f U 0) (ordK S M v) (chgK S M v)‖) (𝓝[rayPts U] 0) (𝓝 0)

variable {Fc : FibreChange C} {D : X.CRData} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc X 𝒜 h) 0)} {s₂ : ℝ}

/-- `v ↦ f(kcen + v)` is sc-smooth. -/
theorem IsFilledSection.isScSmooth_tr (hf : IsFilledSection Fc D f W s₂) {U : Set ((KSrc X 𝒜 h) 0)} (hU : IsRelOpenInQuadrant (KSrc X 𝒜 h) (kquad X 𝒜 h) U) (hUW : ∀ v ∈ U, kcen X 𝒜 h + v ∈ W) :
    IsScSmooth (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) U fun v => f (kcen X 𝒜 h + v) := by
  obtain ⟨-, G, hG, e⟩ := id hU
  have h1 : IsScSmooth (E := KSrc X 𝒜 h) (F := KSrc X 𝒜 h) U fun v => kcen X 𝒜 h + v := (isScSmooth_const_of_mem_smooth hU.isScDomain (kcen_smooth X 𝒜 h)).add hU.isScDomain (isScSmooth_id hU.isScDomain)
  have hD : IsScDomain (KSrc X 𝒜 h) (W ∩ kquad X 𝒜 h) := (show IsRelOpenInQuadrant (KSrc X 𝒜 h) (kquad X 𝒜 h) (W ∩ kquad X 𝒜 h) from ⟨hU.isPartialQuadrant, W, hf.isOpen, rfl⟩).isScDomain
  exact IsScSmooth.comp hU.isScDomain hD hf.smooth h1 fun v hv => ⟨hUW v hv, (kcen_add_mem v).2 (e ▸ hv).2⟩

/-- `SurfaceEnds` depends only on the values of the operator on the sections near the ends. -/
theorem surfaceEnds_congr {𝒩 : Type*} [Fintype 𝒩] [DecidableEq 𝒩] {X' Y' W' : 𝒩 → Type*} [∀ n, NormedAddCommGroup (X' n)] [∀ n, NormedSpace ℝ (X' n)] [∀ n, NormedAddCommGroup (Y' n)] [∀ n, NormedSpace ℝ (Y' n)] [∀ n, NormedAddCommGroup (W' n)] [∀ n, NormedSpace ℝ (W' n)]
    {E₀ F₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] {T T' : E₀ →L[ℝ] F₀} {D : ∀ n, (X' n × W' n) →L[ℝ] Y' n} {ψ : ∀ n, ℝ → X' n →L[ℝ] X' n} {e e₁ : ∀ n, X' n →L[ℝ] E₀} {e' : ∀ n, Y' n →L[ℝ] F₀} {r : ∀ n, E₀ →L[ℝ] X' n}
    (hE : SurfaceEnds T D ψ e e' r) (h₁ : ∀ n, e₁ n = e n) (h₂ : ∀ n x, T' (e n x) = T (e n x)) : SurfaceEnds T' D ψ e₁ e' r := by
  obtain rfl : e₁ = e := funext h₁
  exact ⟨fun n => by have e2 : T' ∘L e₁ n = T ∘L e₁ n := ContinuousLinearMap.ext (h₂ n); rw [e2]; exact hE.ext n, hE.res_self, hE.res_ne⟩

/-- On the sections near the ends `secIncl` is `secJ`. -/
theorem secJ_eq_secIncl {Φ : ScOperator (SecSp 𝒜 h) (kerSp X 𝒜 h)} (hΦ : ∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k) {x : secF 𝒜 h 0} (hx : OffDiscs x) : secJ Φ x = secIncl X 𝒜 h x := by
  have h1 : Φ 0 (incF 𝒜 h 0 x) = kerProj X 𝒜 h 0 (incF 𝒜 h 0 x) := by
    conv_lhs => rw [← kerIncl_secIncl hx]
    exact hΦ _
  change kIn X 𝒜 h (Φ 0 (incF 𝒜 h 0 x)) = kIn X 𝒜 h (kerProj X 𝒜 h 0 (incF 𝒜 h 0 x))
  rw [h1]

set_option maxHeartbeats 2000000 in
/-- **The data exist** for every building with interfaces and nodes and every filled section `f`, on every sufficiently small neighbourhood of the building. -/
theorem exists_buildingNecks (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (hf : IsFilledSection Fc D f W s₂) :
    ∃ W₀ ⊆ W, IsOpen W₀ ∧ kcen X 𝒜 h ∈ W₀ ∧ ∀ U : Set ((KSrc X 𝒜 h) 0), IsRelOpenInQuadrant (KSrc X 𝒜 h) (kquad X 𝒜 h) U → 0 ∈ U → (∀ v ∈ U, kcen X 𝒜 h + v ∈ W₀) → Nonempty (BuildingNecks C f U) := by
  classical
  obtain ⟨G⟩ := nonempty_gaugeOps Fc
  obtain ⟨W₁, w1, S₁, hS₁, hd, hg, -⟩ := exists_isReadSection hf G
  set g : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0 := fun p => G.tgtInv p 0 (f p) with hgdef
  have S : ∀ j, NeckChoice C g j := fun j => (exists_neckChoice hB hg j).some
  have M : AllMaps (h := h) fun j => (S j).𝒯 := fun j => (nonempty_neckMaps _ _ _ _ _ (mem_free_Γ _)).some
  obtain ⟨S₀, hT⟩ := tgt_frI G (fun j => (S j).matched) M
  obtain ⟨W₂, o2, c2, d2⟩ := exists_gaugeDom C S₀
  obtain ⟨Φ, hΦ, hpar, D₀, hD, Z₀, hR⟩ := exists_read_deriv.{0} hB hg (L := chFam S) (fun j => (S j).glue) (fun j => (S j).matched) (fun j => ⟨(S j).h₀, fun m => ((S j).hh m).choose_spec⟩) (fun j => (S j).est) M
  refine ⟨W₁ ∩ W₂, inter_subset_left.trans w1, hg.isOpen.inter o2, ⟨hg.cen_mem, c2⟩, fun U hU h0 hUW => ?_⟩
  have hquad : ∀ v ∈ U, kcen X 𝒜 h + v ∈ kquad X 𝒜 h := fun v hv m => by
    obtain ⟨O, -, e⟩ := hU.relOpen
    have h1 : (kcen X 𝒜 h + v).1.1 m = 0 + v.1.1 m := rfl
    rw [h1, zero_add]
    exact (e ▸ hv : v ∈ O ∩ kquad X 𝒜 h).2 m
  have hUW₁ : ∀ v ∈ U, kcen X 𝒜 h + v ∈ W₁ := fun v hv => (hUW v hv).1
  have sf : IsSc1 (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) U fun v => f (kcen X 𝒜 h + v) := (hf.isScSmooth_tr hU fun v hv => w1 (hUW₁ v hv)).isSc1
  have sg : IsSc1 (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) U fun v => g (kcen X 𝒜 h + v) := (hg.isScSmooth_tr hU hUW₁).isSc1
  have hfg : ∀ v ∈ U, f (kcen X 𝒜 h + v) = G.tgt (kcen X 𝒜 h + v) 0 (g (kcen X 𝒜 h + v)) := fun v hv => (G.tgt_tgtInv hS₁ (hd _ ⟨hUW₁ v hv, hquad v hv⟩) (f (kcen X 𝒜 h + v))).symm
  have hT' := fun v (hv : v ∈ U) => hT S₀ le_rfl _ (d2 _ ⟨(hUW v hv).2, hquad v hv⟩)
  have hR' : ∀ {I : Type} {l : Filter I} {v : I → (KSrc X 𝒜 h) 1}, Tendsto (fun i => (KSrc X 𝒜 h).toBase 1 (v i)) l (𝓝 0) → (∀ᶠ i in l, (KSrc X 𝒜 h).toBase 1 (v i) ∈ U) → (∀ᶠ i in l, ∀ z, twL X 𝒜 h ((KSrc X 𝒜 h).toBase 1 (v i)) z = 0) →
      Tendsto (fun i => ‖scDeriv (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) U (fun v => g (kcen X 𝒜 h + v)) (v i) ∘L secJ Φ -
        (frI 𝒜 h : ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0) ∘L patOp M (chFam S) D₀ Z₀ (pvL X 𝒜 h ((KSrc X 𝒜 h).toBase 1 (v i)))‖) l (𝓝 0) := fun h1 h2 h3 => hR hU hUW₁ h1 h2 h3
  -- the frames and the cut-off functions
  let T : ∀ j, PairFrameAt 𝒜 h j := fun j => (S j).T
  have p₁ : ∀ j, (T j).Φ₁.x ∈ (endSystem δ X.hB).pts := fun j => by rw [(T j).at₁]; exact pairPt_mem_pts X _
  have p₂ : ∀ j, (T j).Φ₂.x ∈ (endSystem δ X.hB).pts := fun j => by rw [(T j).at₂]; exact pairPt_mem_pts X _
  choose B₁ hB₁ using fun j => exists_endCut_disc (T j).Φ₁ (T j).nhd₁ (p₁ j)
  choose B₂ hB₂ using fun j => exists_endCut_disc (T j).Φ₂ (T j).nhd₂ (p₂ j)
  choose C₁ c₁ e₁ using fun j => exists_endCut_one (B₁ j)
  choose C₂ c₂ e₂ using fun j => exists_endCut_one (B₂ j)
  have hC₁ : ∀ j, tsupport (C₁ j).χ.χ ⊆ (X.𝓕.𝔅.chart (T j).Φ₁.x).symm '' closedBall 0 1 := fun j => (e₁ j).le.trans (hB₁ j)
  have hC₂ : ∀ j, tsupport (C₂ j).χ.χ ⊆ (X.𝓕.𝔅.chart (T j).Φ₂.x).symm '' closedBall 0 1 := fun j => (e₂ j).le.trans (hB₂ j)
  have hx : ∀ j j', (T j).Φ₁.x ≠ (T j').Φ₂.x := fun j j' e => by
    rw [(T j).at₁, (T j').at₂] at e
    exact Bool.false_ne_true (congrArg Prod.snd (pairPt_injective X.hB e))
  have hFP := framePairs_neck T 0
  obtain ⟨T₁, T₂, hE⟩ := hg.exists_surfaceEnds (rest_smooth hB) ((hg.smooth 0).mem_smooth ⟨hg.cen_mem, fun _ => le_refl (0 : ℝ)⟩ (kcen_smooth X 𝒜 h)) hU h0 hUW₁ hFP hx C₁ C₂ hC₁ hC₂
  have hoff : ∀ j u, OffDiscs ((T₁ j).pairE (T₂ j) u) := fun j u y hy => (T₁ j).pairE_off (T₂ j) u (fun h1 => hy _ (p₁ j) (hC₁ j h1)) fun h1 => hy _ (p₂ j) (hC₂ j h1)
  have Q₁ : ∀ j, EndRes (T j).Φ₁ (C₁ j) (le_refl 2) 0 (hFP.pos j).le := fun j => (exists_endRes (mapBundle 𝒜 h).isMatched_free (le_refl 2) 0 (C₁ j) (hFP.mem₁ j) (T j).nhd₁ (hFP.pos j).le (hFP.δ₁ j)).some
  have Q₂ : ∀ j, EndRes (T j).Φ₂ (C₂ j) (le_refl 2) 0 (hFP.pos j).le := fun j => (exists_endRes (mapBundle 𝒜 h).isMatched_free (le_refl 2) 0 (C₂ j) (hFP.mem₂ j) (T j).nhd₂ (hFP.pos j).le (hFP.δ₂ j)).some
  have hv0 : Tendsto (fun v : (KSrc X 𝒜 h) 1 => v) (𝓝[rayPts U] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hP : ∀ᶠ v in 𝓝[rayPts U] (0 : (KSrc X 𝒜 h) 1), v ∈ rayPts U := self_mem_nhdsWithin
  have hvU := hP.mono fun v hv => hv.1
  have htw := hP.mono fun v hv => hv.2.1
  have hray := hP.mono fun v hv => hv.2.2
  refine ⟨{
    g := g, S := S, M := M, Φ := Φ, proj := hΦ, C₁ := C₁, C₂ := C₂, T₁ := T₁, T₂ := T₂, Q₁ := Q₁, Q₂ := Q₂, off := hoff
    ends := ?_
    len := fun j => tendsto_lenK hv0 hray j
    necks := fillNecks_dF hpar hΦ hD G hU h0 sf sg hfg hR' hv0 hray c₁ c₂ T₁ T₂ Q₁ Q₂ hoff
    near := tendsto_dF_fillLim hpar hΦ hD G hU h0 sf sg hfg hT' hR' hv0 hvU htw hray }⟩
  refine surfaceEnds_congr (hE fun j => seesEnds_cutE isEndCut_endCut) (fun j => ContinuousLinearMap.ext fun u => secJ_eq_secIncl hΦ (hoff j u)) fun j u => ?_
  have h1 : (secIncl X 𝒜 h ∘L (T₁ j).pairE (T₂ j)) u = secJ Φ ((T₁ j).pairE (T₂ j) u) := (secJ_eq_secIncl hΦ (hoff j u)).symm
  have z1 : (KSrc X 𝒜 h).toBase 1 0 = 0 := map_zero _
  have h2 := congrArg (fun T => T ((T₁ j).pairE (T₂ j) u)) (scDeriv_tgt hpar G hU sf sg hfg (v := 0) (by rw [z1]; exact h0))
  rw [h1]
  refine h2.trans ?_
  change G.tgt (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 0) 0 _ = _
  rw [z1, add_zero]
  exact (G.tgt_kcen 0 _).1

end SFT.Filler
