import SFT.Perturbation.CollarExistsPieces

/-!
# The section structure of the collar formula

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.4.

Let `Λ` satisfy the collar formula near `p`, for end-blind multisections `Λ_b` near the pieces `b` of `p` with the sections `s^b_i` and the weights `σ^b_i`. Near `p` the sections `x ↦ ∑_b A_b(x) s^b_{I(b)}(κ_b(x))` with the weights `∏_b σ^b_{I(b)}`, `I` in the product of the index sets, are a local section structure of `Λ`.

* `nearExact_of_hasPieceForms`: the decompositions of the members near the centre.
* **`exists_collarSections`**: the section structure. The sections do not see the large depths, at the free punctures and in the necks at the interfaces, and vanish near the nodes and on the trivial cylinders.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization

noncomputable section

namespace SFT

open BuildingDisks NodedSurface ChartData SFT.Perturbation StrongPolyfoldBundle Decomposition

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {p : Building H 3 (δ.δ 0).δ} [p.Partition] {db : p.floorPieces → DiscFam δ} {V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ)}

theorem nearExact_of_hasPieceForms (hF : HasPieceForms p db) (hd : ∀ b, IsDiscField (V b) (db b)) (hV : ∀ b, p.piece b ∈ V b) {X : ChartData δ} (DX : X.FormData) {Xb : p.floorPieces → ChartData δ} (DXb : ∀ b, (Xb b).FormData) (hX : X.IsFull) (hXb : ∀ b, (Xb b).IsFull)
    (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)) : NearExact Φ Φb db := by
  filter_upwards [hF V hd hV X DX Xb DXb Φ Φb hX hXb] with σ ⟨κ, h⟩ U hU 𝒩
  filter_upwards [h 0 U hU 𝒩] with L ⟨N, A, h1, h2, _, h3⟩
  filter_upwards [h1.mem_nhds h2] with x hx hxO
  obtain ⟨hq, β, Ψ, a1, D, a2, a3, _⟩ := h3 x hx hxO
  exact ⟨_, hq, β, Ψ, a1, D, a2, a3⟩

/-- The condition `IsBlind` near the centre of the chart gives this condition near every object of the domain. -/
theorem ChartTriv.isBlind_recentre {R : CRRep δ} {x z : R.S.A.Obj} (T : ChartTriv R x) (hT : (T.pt x).1 = T.i.X.center) (hz : z ∈ T.V) {d : T.i.X.Srf.S → OpenPartialHomeomorph T.i.X.Srf.S ℂ} {L : ℝ} {O : Set R.S.A.Obj} (hO : O ⊆ T.V) {s : R.S.A.Obj → R.S.A.W} (hs : ∀ y ∈ O, R.S.A.P (s y) = y)
    (h : T.IsBlind d L O s) : (T.recentre hz).IsBlind d L O s := by
  obtain ⟨h1, h2, W, h3, h4, h5⟩ := (T.isBlind_iff hO hs).1 h
  exact (T.isBlind_recentre_iff hz hO hs).2 ⟨h1, h2, W, h3, fun y hy => h4 ⟨hy.1, by rw [hT]; exact CenterFam.mem_dom_center (A := T.i.X.toFam) y⟩, h5⟩

/-- **The section structure of the collar formula.** -/
theorem exists_collarSections {R : CRRep δ} {x : R.S.A.Obj} (T : ChartTriv R x) (hT : T.ψ x = T.i.X.centerPt) (hA : T.i.X.AreaNear) (Φ : Building.Iso p (T.i.X.glued T.i.X.center T.i.X.center_mem)) {xb : p.floorPieces → R.S.A.Obj} (Tb : ∀ b, ChartTriv R (xb b)) (hTb : ∀ b, (Tb b).ψ (xb b) = (Tb b).i.X.centerPt)
    (Φb : ∀ b, Building.Iso (p.piece b) ((Tb b).i.X.glued (Tb b).i.X.center (Tb b).i.X.center_mem)) {Λb : p.floorPieces → FormSpace δ → ℚ≥0} {Λ : FormSpace δ → ℚ≥0} (hmem : ∀ b, (ebClass R).mem (pullΛ R (Λb b)) (xb b))
    (hU : UniqueNearId p db) (hF : HasPieceForms p db) (hd : ∀ b, IsDiscField (V b) (db b)) (hV : ∀ b, p.piece b ∈ V b) (hS : ∀ b, HasStraightCollar (Tb b).i.X (db b) (Λb b)) (hΛ : IsCollarAt stdRho p db Λb Λ) :
    ∃ (L : ℝ) (O : Set R.S.A.Obj) (k : ℕ) (s : Fin k → R.S.A.Obj → R.S.A.W) (σ : Fin k → ℚ≥0), IsOpen O ∧ x ∈ O ∧ O ⊆ T.V ∧ IsLocalRepOn R.S.A (pullΛ R Λ) O s σ ∧ (∀ j, IsNeckBlind T T.i.X.𝓕.𝔅.chart L O (s j)) ∧
      ∀ z ∈ O, ∀ hz : z ∈ T.V, ∀ j, (T.recentre hz).IsBlind T.i.X.𝓕.𝔅.chart L O (s j) := by
  classical
  have hXf := T.i.full
  have hXbf := fun b => (Tb b).i.full
  have hV' : ∀ b, (Tb b).i.X.glued (Tb b).i.X.center (Tb b).i.X.center_mem ∈ V b := fun b => (hd b).invariant _ _ ⟨Φb b⟩ (hV b)
  choose Ob k s σb Wb ℓ₀ o1 o2 o3 o4 o5 o6 o7 o8 using fun b => (Tb b).exists_pieceSections (hTb b) (hmem b)
  -- the support
  let Kb : ∀ b, Set (NodedSurface.sigma (Tb b).i.X.Y).S := fun b => (Wb b ∪ discPart (X := (Tb b).i.X.Srf) (Tb b).i.X.𝓕.𝔅.chart (Tb b).i.X.freePts (ℓ₀ b))ᶜ
  obtain ⟨𝒩₃, Tk, hTk, hTt, hsup⟩ := exists_supportTest Φ Φb (K := Kb) fun b => core_support Φb b (o5 b) (o6 b) (ℓ₀ b)
  obtain ⟨M, hM⟩ := (Set.finite_range ℓ₀).bddAbove
  obtain ⟨ℓ₁, hℓ₁⟩ := exists_discPart_disjoint (X := T.i.X.Srf) (K := Tk) T.i.X.hB.finite_punct (fun z _ => isHolChart_discs T.i.X z) hTk.1.isClosed fun z hz h => hTk.2 z h (Or.inl hz)
  -- the choice of `σ` and `L`
  have hE := nearExact_of_hasPieceForms hF hd hV T.i.D.toFormData (fun b => (Tb b).i.D.toFormData) hXf hXbf Φ Φb
  obtain ⟨σ, ⟨U₁, u1, 𝒩₁, h1⟩, ⟨U₂, u2, 𝒩₂, h2⟩, ⟨κ, h3⟩, h4, hσ⟩ := ((exists_same hA hXf hXbf Φ Φb hU hd hV hS hE).and ((isCollarValue_of_isCollarAt hU hd hV hΛ hXf hXbf Φ Φb).and ((hF V hd hV _ T.i.D.toFormData _ (fun b => (Tb b).i.D.toFormData) Φ Φb hXf hXbf).and
    ((eventually_all.2 fun b => eventually_isRatio (Tb b).i.X (hd b) (hV' b)).and (eventually_ge_atTop 0))))).exists
  let U : ∀ b, Set ((Tb b).i.X.Sp 0) := fun b => (U₁ b ∩ U₂ b) ∩ ({r | ∀ hr : r ∈ (Tb b).i.X.O, (ULift.up ⟨r, hr⟩ : (Tb b).i.X.Space) ∈ (Tb b).V' ∧ (Tb b).objAt r ∈ Ob b} ∩ {q | ∀ z (hz : z ∈ (Tb b).i.X.B.neg ∪ (Tb b).i.X.B.pos), IsRatio (Tb b).i.X (db b) σ hz q})
  have hUn : ∀ b, U b ∈ 𝓝 (Tb b).i.X.center := fun b => inter_mem (inter_mem (u1 b) (u2 b)) (inter_mem ((Tb b).eventually_objAt (hTb b) (o1 b) (o2 b)) (h4 b))
  obtain ⟨L, ⟨ℓ, W, hW, h1⟩, h2, ⟨N, A, n1, n2, n3, n4⟩, hL, hLM⟩ := (h1.and (h2.and ((h3 (M + 1) U hUn ((𝒩₁.union 𝒩₂).union 𝒩₃)).and ((eventually_gt_atTop 0).and (eventually_ge_atTop (M + 1)))))).exists
  obtain ⟨N', hN'sub, hN', hcN'⟩ := _root_.mem_nhds_iff.1 (inter_mem (inter_mem (n1.mem_nhds n2) hW) (inter_mem h2 (eventually_injOn_pr hTk)))
  have hc : (T.pt x).1 = T.i.X.center := by rw [ChartTriv.pt, hT]; rfl
  -- the sections
  let ξ : (∀ b, Fin (k b)) → T.i.X.Sp 0 → T.i.X.Fm 0 := fun I y => ∑ b, A b y ((Tb b).vec (s b (I b) ((Tb b).objAt (κ L b y))))
  let O : Set R.S.A.Obj := T.V ∩ {y | (T.pt y).1 ∈ N'}
  have hO : IsOpen O := T.iso.base.isScSmoothOn.continuousOn.isOpen_inter_preimage T.iso.base.isOpen_source (hN'.preimage (continuous_subtype_val.comp continuous_uliftDown) : IsOpen {y : T.i.X.Space | y.down.1 ∈ N'})
  let Lf : ℝ := max ℓ ℓ₁ + 1
  -- the decomposition over a point of `O`
  have key : ∀ y ∈ O, ∃ (hq : ∀ b, κ L b (T.pt y).1 ∈ (Tb b).i.X.O) (β : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ : ∀ b, Building.Iso (β b) ((Tb b).i.X.glued (κ L b (T.pt y).1) (hq b))) (D : Decomposition stdRho L db β (T.bld y)),
      (∀ b, κ L b (T.pt y).1 ∈ U b) ∧ D.IsExact (fun b => pullDiscs (Ψ b) (normDiscs (Tb b).i.X (db b) σ (κ L b (T.pt y).1) (hq b))) ∧ D.IsNearId Φ Φb ((𝒩₁.union 𝒩₂).union 𝒩₃) (Building.Iso.refl _) Ψ ∧
      ∃ θs : ∀ b, Fin (k b) → (T.bld y).Forms, (∀ b i, D.IsPushForm b (M + 1) ((Ψ b).symm.actCLE ((Tb b).secForm (s b i) _ (hq b))) (θs b i)) ∧
        ∀ (I : ∀ b, Fin (k b)) (w : R.S.A.P ⁻¹' {y}), w.1 = T.ofVec (ξ I) y → Building.Forms.up _ (T.form y w) = ∑ b, θs b (I b) := by
    intro y hy
    obtain ⟨⟨hyN, -⟩, -⟩ := hN'sub hy.2
    obtain ⟨hq, β, Ψ, a1, D, a2, a3, a4⟩ := n4 _ hyN (T.pt y).2
    have hv : ∀ b i, (Tb b).vec (s b i ((Tb b).objAt (κ L b (T.pt y).1))) ∈ (Tb b).i.D.model.fib ⟨_, hq b⟩ := fun b i => by
      obtain ⟨c1, c2⟩ := (a1 b).2.1 (hq b)
      have c3 := (Tb b).vec_mem (o3 b c2) (((o4 b).2.1 i).1 _ c2)
      rwa [(Tb b).pt_objAt (hq b) c1] at c3
    choose hfib hpush using a4
    refine ⟨hq, β, Ψ, D, a1, a2, a3, fun b i => T.i.D.formOf (T.pt y) _ (hfib b _ (hv b i)), fun b i => ?_, fun I w hw => ?_⟩
    · rw [ChartTriv.secForm, (Tb b).wForm_eq (hv b i)]
      exact hpush b _ (hv b i)
    · rw [T.up_form_ofVec (ξ I) hy.1 (Submodule.sum_mem _ fun b _ => hfib b _ (hv b (I b))) w hw]
      exact T.i.D.formOf_sum Finset.univ fun b => hfib b _ (hv b (I b))
  -- the support of the forms on the pieces
  have hsupp : ∀ y ∈ O, ∀ (hq : ∀ b, κ L b (T.pt y).1 ∈ (Tb b).i.X.O) {β : p.floorPieces → Building H 3 (δ.δ 0).δ} (Ψ : ∀ b, Building.Iso (β b) ((Tb b).i.X.glued (κ L b (T.pt y).1) (hq b))), (∀ b, κ L b (T.pt y).1 ∈ U b) → ∀ b i ζ v,
      ((Ψ b).symm.actCLE ((Tb b).secForm (s b i) _ (hq b))).eval ζ v ≠ 0 → ∃ y' ∈ Kb b, y' ∈ MultiDisks.dom (Tb b).i.X.𝓕.𝔅.𝒟 (gluePar (κ L b (T.pt y).1).1) ∧ (Ψ b).φ.symm.φ ((Tb b).i.X.pr (κ L b (T.pt y).1) y') = ζ := by
    intro y _ hq β Ψ hqU b i ζ v hne
    obtain ⟨c1, c2⟩ := (hqU b).2.1 (hq b)
    obtain ⟨y', e1, e2, e3⟩ := o8 b i _ (hq b) c1 c2 _ _ hne
    exact ⟨y', e3, e1, by rw [e2]; exact (Ψ b).φ.symm_φ_apply ζ⟩
  have hdepth : ∀ y ∈ O, ∀ (hq : ∀ b, κ L b (T.pt y).1 ∈ (Tb b).i.X.O) {β : p.floorPieces → Building H 3 (δ.δ 0).δ} (Ψ : ∀ b, Building.Iso (β b) ((Tb b).i.X.glued (κ L b (T.pt y).1) (hq b))) (D : Decomposition stdRho L db β (T.bld y)), (∀ b, κ L b (T.pt y).1 ∈ U b) →
      D.IsExact (fun b => pullDiscs (Ψ b) (normDiscs (Tb b).i.X (db b) σ (κ L b (T.pt y).1) (hq b))) → ∀ b i, ∀ ζ ∉ D.depthLE (M + 1) b, ∀ v, ((Ψ b).symm.actCLE ((Tb b).secForm (s b i) _ (hq b))).eval ζ v = 0 := by
    intro y hy hq β Ψ D hqU hD b i ζ hζ v
    by_contra hne
    obtain ⟨y', e1, e2, rfl⟩ := hsupp y hy hq Ψ hqU b i ζ v hne
    have hrat : D.HasRatio Ψ σ := fun e w hw => exists_ratio_end hD (fun b => (hqU b).2.2) e hw
    exact hζ (D.depthLE_mono (by linarith [hM (mem_range_self b)]) b (mem_depthLE (ℓ₀ := ℓ₀ b) hrat hσ e2 fun h => e1 (Or.inr h)))
  -- the forms vanish off `Tk`
  have hvan : ∀ y ∈ O, ∀ (I : ∀ b, Fin (k b)) (w : R.S.A.P ⁻¹' {y}), w.1 = T.ofVec (ξ I) y → ∀ S : Set T.i.X.Srf.S, (∀ t ∈ Tk, t ∉ S) → VanishesOn S (T.form y w) := by
    intro y hy I w hw S hS ζ hζ
    obtain ⟨hq, β, Ψ, D, a1, a2, a3, θs, a4, a5⟩ := key y hy
    refine ContinuousLinearMap.ext fun v => ?_
    have e1 := a5 I w hw
    refine (congrArg (fun e : (T.bld y).Forms => e.eval ζ v) e1).trans ?_
    exact sum_eval_eq_zero (K := Kb) (T := Tk) (hsup D (Building.Iso.refl _) Ψ a3.right) (fun b => a4 b (I b)) (fun b ζ v h => let ⟨y', e1, _, e3⟩ := hsupp y hy hq Ψ a1 b (I b) ζ v h; ⟨y', e1, e3⟩) a2 hL
      (fun t ht h => hS t ht (hζ t ((hN'sub hy.2).2.2.1 ht) h)) v
  have hsame : ∀ y ∈ O, ∀ y' ∈ O, AgreesToDepthNeck T.i.X.𝓕.𝔅.chart Lf (T.pt y) (T.pt y') → ∀ (I : ∀ b, Fin (k b)) (w : R.S.A.P ⁻¹' {y}) (w' : R.S.A.P ⁻¹' {y'}), w.1 = T.ofVec (ξ I) y → w'.1 = T.ofVec (ξ I) y' → SameForm (T.form y w) (T.form y' w') := by
    intro y hy y' hy' ha I w w' hw hw'
    obtain ⟨hq, β, Ψ, D, a1, a2, a3, θs, a4, a5⟩ := key y hy
    obtain ⟨hq', β', Ψ', D', a1', a2', a3', θs', a4', a5'⟩ := key y' hy'
    refine h1 _ (hN'sub hy.2).1.2 _ (hN'sub hy'.2).1.2 (T.pt y).2 (T.pt y').2 (AgreesOff.mono ha (discPart_anti _ _ (by linarith [le_max_left ℓ ℓ₁]))) D D' Ψ Ψ' (fun b => (a1 b).1.1) (fun b => (a1' b).1.1) a2 a2' a3.left.left a3'.left.left (fun b r hr => (Tb b).secForm (s b (I b)) r hr)
      (Building.Forms.up _ (T.form y w)) (Building.Forms.up _ (T.form y' w')) ?_ ?_
    · rw [a5 I w hw]; exact isCoreForm_sum a2 hL hLM (fun b => a4 b (I b)) fun b => hdepth y hy hq Ψ D a1 a2 b (I b)
    · rw [a5' I w' hw']; exact isCoreForm_sum a2' hL hLM (fun b => a4' b (I b)) fun b => hdepth y' hy' hq' Ψ' D' a1' a2' b (I b)
  have hP : ∀ y ∈ O, ∀ I, R.S.A.P (T.ofVec (ξ I) y) = y := fun y _ I => T.isSection_ofVec (ξ I) y
  have hb2 : T.i.X.freePts ⊆ T.i.X.B.punct := fun z hz => hz.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inl (Or.inl h)
  have hdj : ∀ t ∈ Tk, t ∉ discPart (X := T.i.X.Srf) T.i.X.𝓕.𝔅.chart T.i.X.B.punct (Lf - 1) := fun t ht h => hℓ₁ t ht (discPart_anti _ _ (by change ℓ₁ ≤ max ℓ ℓ₁ + 1 - 1; linarith [le_max_right ℓ ℓ₁]) h)
  -- the section structure
  let ε := Fintype.equivFin (∀ b, Fin (k b))
  refine ⟨Lf, O, Fintype.card (∀ b, Fin (k b)), fun j => T.ofVec (ξ (ε.symm j)), fun j => ∏ b, σb b (ε.symm j b), hO, ⟨T.mem, by change (T.pt x).1 ∈ N'; rw [hc]; exact hcN'⟩, inter_subset_left, ⟨fun j => Finset.prod_pos fun b _ => (o4 b).1 _, fun j => ?_, ?_, fun w hw => ?_⟩, fun j => ⟨?_, ?_⟩,
    fun z hzO hz j => T.isBlind_recentre hc hz inter_subset_left (fun y hy => hP y hy _) ⟨?_, ?_, Tkᶜ, hTk.1.isClosed.isOpen_compl, fun z hz h => hTk.2 z h (Or.inr hz.1), ?_⟩⟩
  · refine (isScPlusSectionOn_branch T Tb o3 (s := fun b => s b (ε.symm j b)) (fun b => (o4 b).2.1 _) n1 (κ := fun b => κ L b) (fun b => (n3 b).1) (A := A) (fun b => (n3 b).2) (fun b y hy hyO => ?_) fun b y hy hyO h ζ hζ => ?_).mono hO fun y hy => ⟨hy.1, (hN'sub hy.2).1.1⟩
    · obtain ⟨hq, β, Ψ, a1, -⟩ := n4 y hy hyO
      exact ⟨hq b, (a1 b).2.1 (hq b)⟩
    · obtain ⟨hq, β, Ψ, a1, D, a2, a3, a4⟩ := n4 y hy hyO
      exact (a4 b ζ hζ).choose
  · rw [ε.symm.sum_comp (fun I : ∀ b, Fin (k b) => ∏ b, σb b (I b)), ← Fintype.piFinset_univ, ← Finset.prod_univ_sum]
    exact Finset.prod_eq_one fun b _ => (o4 b).2.2.1
  · obtain ⟨y, hy⟩ : ∃ y, y = R.S.A.P w := ⟨_, rfl⟩
    have hyO : y ∈ O := hy ▸ hw
    rw [← hy]
    obtain ⟨hq, β, Ψ, D, a1, a2, a3, θs, a4, a5⟩ := key y hyO
    rw [T.pullΛ_form Λ hyO.1 ⟨w, hy.symm⟩]
    have hval := (hN'sub hyO.2).2.1 (T.pt y).2 D Ψ (fun b => (a1 b).1.2) a2 a3.left.right (Building.Forms.up _ (T.form y ⟨w, hy.symm⟩))
    have hform : ∀ b (η : (β b).Forms), Λb b (formClass (β b) η) = ∑ i, if η = (Ψ b).symm.actCLE ((Tb b).secForm (s b i) _ (hq b)) then σb b i else 0 := fun b η => by
      obtain ⟨c1, c2⟩ := (a1 b).2.1 (hq b)
      rw [← formClass_iso (Ψ b) η, (Tb b).eval_formClass_secForm (o3 b) (o4 b) (hq b) c1 c2]
      refine Finset.sum_congr rfl fun i _ => if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
      · rw [← h, actCLE_symm]
      · rw [h]; exact actCLE_symm (Ψ b).symm _
    have hsum : Λ (formClass (T.bld y) (Building.Forms.up _ (T.form y ⟨w, hy.symm⟩))) = ∑ I : ∀ b, Fin (k b), if Building.Forms.up _ (T.form y ⟨w, hy.symm⟩) = ∑ b, θs b (I b) then ∏ b, σb b (I b) else 0 := by
      convert IsCollarValue.eq_sum a2 hL hLM a4 (hdepth y hyO hq Ψ D a1 a2) hform hval
    refine hsum.trans ?_
    refine (Equiv.sum_comp ε.symm fun I : ∀ b, Fin (k b) => if Building.Forms.up _ (T.form y ⟨w, hy.symm⟩) = ∑ b, θs b (I b) then ∏ b, σb b (I b) else 0).symm.trans ?_
    refine Finset.sum_congr rfl fun j _ => if_congr ?_ rfl rfl
    rw [← a5 (ε.symm j) ⟨_, hP y hyO (ε.symm j)⟩ rfl]
    refine ⟨fun h => congrArg Subtype.val (T.form_injective hyO.1 (congrArg ULift.down h)), fun h => ?_⟩
    rw [show (⟨w, hy.symm⟩ : R.S.A.P ⁻¹' {y}) = ⟨_, hP y hyO (ε.symm j)⟩ from Subtype.ext h]
  · exact fun y hy w hw => hvan y hy _ w hw _ fun t ht h => h.elim (hdj t ht) (hTt t ht)
  · exact fun y hy y' hy' ha w w' hw hw' => hsame y hy y' hy' ha _ w w' hw hw'
  · exact fun y hy w hw => hvan y hy _ w hw _ fun t ht h => hdj t ht (discPart_mono _ hb2 _ h)
  · exact fun y hy y' hy' ha w w' hw hw' => hsame y hy y' hy' (AgreesOff.mono ha (discPart_mono _ hb2 _)) _ w w' hw hw'
  · exact fun y hy w hw => hvan y hy _ w hw _ fun t ht h => h ht

end SFT
