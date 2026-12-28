import SFT.Orientation.UnionPartition
import SFT.Orientation.UnionCoordGerm
import SFT.Orientation.FloorCoordRead
import SFT.Perturbation.ProductPositionFaceLemmas
import SFT.Perturbation.ProductPositionRestrDeriv

/-!
# The tangent vectors at a building and at its parts, as restrictions

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 14.1 and §18.3–18.4.

Let `F` be compatible charts at a building with one floor and at parts of it which cover it (`UnionSetup`).

* `UnionSetup.dg_surjective`: every tangent vector at the building is the derivative of a variation. There are no interfaces.
* `BuildingData.Agree.cancel`: if two parts `C₂ ⊆ C₁` of `B` agree with `B`, then `C₂` agrees with `C₁`.
* **`UnionSetup.isRestrPair`**: the derivatives of one variation at the building and at the part `k` are related by the restriction to the part, and so are their images under operators which are related along the germ.
* **`UnionSetup.isRestrPair_parts`**: the same for two parts, one of which lies in the other.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric TopologicalSpace Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open BuildingDisks CylEnd NodedSurface EndSystem EndSystem.EndBundle EndSystem.Partition ChartData SFT.Orientation Filler SecCoord RetractBundle Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. Parts of parts -/

/-- **Two parts, one in the other.** -/
theorem BuildingData.Agree.cancel {X X₁ X₂ : NodedSurface} {B : BuildingData H X} {C₁ : BuildingData H X₁} {C₂ : BuildingData H X₂} {e₁ : X₁.S → X.S} {e₂ : X₂.S → X.S} (h₁ : BuildingData.Agree e₁ C₁ B 0) (h₂ : BuildingData.Agree e₂ C₂ B 0) {σ : X₂.S → X₁.S} (hσ : ∀ y, e₁ (σ y) = e₂ y) :
    BuildingData.Agree σ C₂ C₁ 0 := by
  have hf := h₁.emb.factor h₂.emb hσ
  have ht : ∀ y v, tm X₁ X e₁ (σ y) (tm X₂ X₁ σ y v) = tm X₂ X e₂ y v := fun y v =>
    (h₁.emb.tm_comp hf y v).symm.trans (congrArg (fun φ : X₂.S → X.S => tm X₂ X φ y v) (funext hσ))
  refine ⟨hf, fun y => ?_, fun y y' => ?_, fun y x hx => ?_, fun y => ?_, fun y => ?_, fun y => ?_, fun y => ?_, fun y => ?_, fun y => ?_, fun y y' => ?_⟩
  · have a1 := h₁.floor (σ y)
    have a2 := h₂.floor y
    rw [hσ] at a1
    omega
  · rw [← h₁.nodes, hσ, hσ, h₂.nodes]
  · obtain ⟨z, hz⟩ := h₂.node_mem y (e₁ x) (hσ y ▸ (h₁.isNode_iff _ _).2 hx)
    exact ⟨z, h₁.emb.injective ((hσ z).trans hz)⟩
  · rw [← h₁.mark, hσ, h₂.mark]
  · rw [← h₁.pos, hσ, h₂.pos]
  · rw [← h₁.neg, hσ, h₂.neg]
  · rw [h₂.orbit, h₁.orbit, hσ]
  · rw [h₂.a, h₁.a, hσ]
  · rw [h₂.u, h₁.u, hσ]
  · rw [h₂.angle, h₁.angle, hσ, hσ, ← preimage_comp]
    refine congrArg (· ⁻¹' _) (funext fun q => ?_)
    exact Prod.ext (ht y q.1).symm (ht y' q.2).symm

/-- The tangent maps of the inclusions of two parts, one in the other. -/
theorem tm_of_parts {X X₁ X₂ : NodedSurface} {e₁ : X₁.S → X.S} {e₂ : X₂.S → X.S} {σ : X₂.S → X₁.S} (h₁ : NodedSurface.IsEmb (X := X) (Y := X₁) e₁) (h : NodedSurface.IsEmb (X := X₁) (Y := X₂) σ) (hσ : ∀ y, e₁ (σ y) = e₂ y) (y : X₂.S) (v : E2) :
    tm X₁ X e₁ (σ y) (tm X₂ X₁ σ y v) = tm X₂ X e₂ y v :=
  (h₁.tm_comp h y v).symm.trans (congrArg (fun φ : X₂.S → X.S => tm X₂ X φ y v) (funext hσ))

/-- If the fields `A₁`, `A₂` of endomorphisms on two parts, one in the other, are the restrictions of `A`, then `A₂` is the restriction of `A₁`. -/
theorem var_of_parts {X X₁ X₂ : NodedSurface} {e₁ : X₁.S → X.S} {e₂ : X₂.S → X.S} {σ : X₂.S → X₁.S} (h₁ : NodedSurface.IsEmb (X := X) (Y := X₁) e₁) (h : NodedSurface.IsEmb (X := X₁) (Y := X₂) σ) (hσ : ∀ y, e₁ (σ y) = e₂ y)
    {A : Omega01 X.j} {A₁ : Omega01 X₁.j} {A₂ : Omega01 X₂.j} (k₁ : ∀ y v, tm X₁ X e₁ y (A₁.val y v) = A.val (e₁ y) (tm X₁ X e₁ y v)) (k₂ : ∀ y v, tm X₂ X e₂ y (A₂.val y v) = A.val (e₂ y) (tm X₂ X e₂ y v)) (y : X₂.S) (v : E2) :
    tm X₂ X₁ σ y (A₂.val y v) = A₁.val (σ y) (tm X₂ X₁ σ y v) := by
  refine h₁.tm_injective (σ y) ((tm_of_parts h₁ h hσ y _).trans ((k₂ y v).trans (Eq.trans ?_ (k₁ (σ y) _).symm)))
  rw [tm_of_parts h₁ h hσ, hσ]

/-- Two values which differ from one by shifts. -/
theorem add_shift_sub {V : Type*} [AddCommGroup V] {a b c c' : ℝ × V} {r₁ r₂ : ℝ} (h₂ : a = c + (r₂, 0)) (h₁ : b = c' + (r₁, 0)) (h : c = c') : a = b + (r₂ - r₁, 0) := by
  subst h₂ h₁ h
  exact Prod.ext (by simp) (by simp)

/-- For one embedding `tanG` is the identity on the tangent vectors; here the two charts have the same map into `ℝ^N`, but not by definition. -/
theorem eq_tanG_of_eq {X X₂ : NodedSurface} {W : EndSystem X} {κ : Type} [Fintype κ] [DecidableEq κ] {Ψ Ψ' : Q → κ → ℝ} (hΨ : Ψ' = Ψ) (ℬ : Ambient J Ψ) (ℬ' : Ambient J Ψ') {u : X.S → Q} {u' : X₂.S → Q} {e : X.Iso X₂} (hu : ∀ z, u z = u' (e.φ z))
    {z : X.S} (hz : z ∉ W.pts) {w w' : ℝ × (κ → ℝ)} (hw : ℬ.aP (Ψ (u z)) w = w) (h : w' = w) : w' = tanG e ℬ ℬ' u' z w := by
  subst hΨ
  exact h.trans (SFT.tanG_self ℬ ℬ' (W := W) (fun z _ => hu z) hz hw).symm

namespace UnionSetup

attribute [local instance 10] Classical.propDecidable
attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds

variable {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {bp : orbits H → Q}
  {x : a.S.A.X.PObj.Level 1} {𝒦 : Type} {F : UnionSetup a x 𝒦}

variable (F) in
/-- The part `k` agrees with the building. -/
theorem agree (k : 𝒦) : BuildingData.Agree (F.e k) (F.C k) F.B 0 := by
  have h := (F.𝔮 k).agree
  have h1 : ((F.𝔮 k).i : ℕ) = 0 := by have := (F.𝔮 k).i.2; have := F.top; omega
  rwa [h1] at h

/-! ## 2. The derivatives of the variations -/

variable {U : Set (F.X.Var 0)} (G : F.GermDom U)

/-- The point of the chart over `x`, on the level 1. -/
abbrev z₁ (F : UnionSetup a x 𝒦) : F.X.Sp 1 := levelLift F.T.chart.φ 1 (a.S.A.X.PObj.levelVal 1 x)

theorem toBase_z₁ : F.X.Sp.toBase 1 F.z₁ = F.X.center := (a.S.A.X.PObj.toBase_levelLift F.T.chart.isChart (F.T.chart_source.symm.subset F.t.mem) (levelVal_mem x)).trans (congrArg Subtype.val F.pt_center)

include G in
/-- **The derivative of the variation** is the derivative of the retraction. -/
theorem scDeriv_var_eq (u : F.X.Var 0) : scDeriv (E := F.X.Var) (F := F.X.Sp) U F.X.var 0 u = scDeriv F.X.retr.U F.X.retr F.z₁ (F.X.ins 0 u) := by
  have hU := relOpen_univ' G.isOpen
  have h0 : (0 : F.X.Var 1) ∈ F.X.Var.lvlSet U 1 := by rw [ScBanach.mem_lvlSet, map_zero]; exact G.zero_mem
  have h1 := scDeriv_add_const (V := F.X.Var) (F := F.X.Sp) G.isOpen G.zero_mem (F.X.center_smooth F.smooth_center) (F.X.ins.isScSmooth hU.isScDomain) u
  have hm : MapsTo (fun u => F.X.ins 0 u + F.X.center) U F.X.retr.U := fun u hu => (congrArg (· ∈ F.X.retr.U) (add_comm F.X.center (F.X.ins 0 u))).mp (G.var hu)
  have h2 := scDeriv_comp_apply' hU F.X.retr.relOpen h1.1.isSc1 F.X.retr.isScSmooth.isSc1 hm h0 u
  have h3 : levelMap (fun u : F.X.Var 0 => F.X.ins 0 u + F.X.center) 1 (0 : F.X.Var 1) = F.z₁ := levelMap_eq_of_toBase_eq (by rw [toBase_z₁, map_zero, map_zero, zero_add])
  have h4 : (F.X.retr ∘ fun u : F.X.Var 0 => F.X.ins 0 u + F.X.center) = F.X.var := funext fun u => congrArg F.X.retr (add_comm _ _)
  rw [h3, h4, h1.2, F.X.ins.scDeriv_eq hU.isScDomain h0] at h2
  exact h2.symm

variable (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : IsSection a.S.A.P a.F) {hys : a.S.A.X.PObj.levelVal 1 x ∈ a.S.A.X.PObj.smoothSet} {hyb : ∀ k, a.S.A.X.PObj.levelVal 1 (F.xb k) ∈ a.S.A.X.PObj.smoothSet}

set_option maxHeartbeats 1600000 in
-- the coordinates of the germ are those of the chart
/-- **Every tangent vector at the building is the derivative of a variation.** -/
theorem dg_surjective : Surjective ((partGerm G ha hF).dg hys) := fun t => by
  obtain ⟨β, hβ⟩ := exists_chartVec_eq ((partGerm G ha hF).point hys) rfl t
  obtain ⟨ζ, hζ⟩ := mem_range_scDeriv_of_model F.T.chart F.X.retr (fun p hp => (F.T.mem_chart_O.1 hp).choose) (F.T.chart_source.symm.subset F.t.mem) β
  refine ⟨(ζ.1.2, ζ.2), Subtype.ext ?_⟩
  have h2 : F.X.ins 0 (ζ.1.2, ζ.2) = ζ := Prod.ext (Prod.ext (funext fun m => (F.r_zero ζ m).symm) rfl) rfl
  exact (scDeriv_var_eq G _).trans ((congrArg (scDeriv F.X.retr.U F.X.retr F.z₁) h2).trans (hζ.trans hβ))

/-! ## 3. The restrictions -/

variable (S : CentreSetup a 𝔉 bp hys) (hT : S.T = F.T) (k : 𝒦) (S' : CentreSetup a 𝔉 bp (hyb k)) (hT' : S'.T = F.Tb k)

/-- The variables of a tangent vector exist. -/
theorem _root_.SFT.CentreSetup.exists_isVarOf_transferT (S : CentreSetup a 𝔉 bp hys) (p : ChartPoint a.S.A.B (a.S.A.X.PObj.levelVal 1 x)) (t : ↥p.T) :
    ∃ w : DomX S.T.i.X S.𝒜 S.h, IsVarOf S.D₀ ((p.transferT (S.T.centrePt S.T.mem hys) t : ↥(S.T.centrePt S.T.mem hys).T) : (S.T.centrePt S.T.mem hys).c.φ.model.E 0) w :=
  Exists.elim (S.exists_unip_lam p) fun _ H => ⟨_, H.2.2 t⟩

set_option maxHeartbeats 3200000 in
-- the coordinates of the germ are those of the chart
/-- **The restriction to the part `k`.** -/
theorem isRestrPair {h : BuildingData.Agree (F.e k) (F.Xb k).B F.X.B 0} {h0 : F.X.B.top = 0} {τ : ((h.parts h0 F.X.hB).surf true).Iso (F.Xb k).Srf} (hτ : ∀ z, F.e k (τ.φ z) = (h.parts h0 F.X.hB).val true z) (hcτ : CompatOn τ ((h.parts h0 F.X.hB).sys true) (endSystem δ (F.Xb k).hB))
    (w : F.X.Var 0) (ζ : ↥((partGerm G ha hF).point hys).K) :
    CentreSetup.IsRestrPair (S.withT hT) (S'.withT hT') (F.e k) h h0 τ ((partGerm G ha hF).dg hys w) ((partGerm G ha hF).dgb hyb k w) ζ ((partGerm G ha hF).res hys hyb k ζ) where
  vals w₁ hw₁ := by
    have hz' : ∀ z ∉ ((h.parts h0 F.X.hB).sys true).pts, (h.parts h0 F.X.hB).val true z ∉ (endSystem δ F.X.hB).pts := fun z hz h1 => hz ((pts_restr ((h.parts h0 F.X.hB).sat true)).2 h1)
    refine Exists.elim ((S'.withT hT').exists_isVarOf_transferT ((partGerm G ha hF).pointb hyb k) ((partGerm G ha hF).dgb hyb k w)) fun w' hw' => ?_
    have hr := isRestrVar_dg G ha hF S hT k S' hT' w (w₁ := w₁) (w' := w') (by with_reducible exact hw₁) (by with_reducible exact hw')
    refine Exists.elim hr.values fun r hr' => ⟨w', hw', ⟨r, fun z hz => ?_⟩, hr.var⟩
    refine eq_tanG_of_eq (W := (h.parts h0 F.X.hB).sys true) (Ψ := emC F.X.L) (Ψ' := emC (F.Xb k).L) rfl (S.withT hT).𝒜 (S'.withT hT').𝒜 (u := fun z => F.X.B.u ((h.parts h0 F.X.hB).val true z)) (h.u_partIso hτ) hz ?_ ?_
    · exact aP_add_shift _ _ (aP_fullEv (S.withT hT).𝒜 (S.withT hT).h (le_refl 2) 0 (S.withT hT).D₀ w₁.2 (hz' z hz)) r
    · exact (hr' (τ.φ z) fun h1 => hz ((hcτ.pts z).2 h1)).trans (congrArg (fun y => fullEv 0 (isMatched_mapBundle (S.withT hT).𝒜 (S.withT hT).h) ((S.withT hT).D₀.fields (S.withT hT).𝒜 (S.withT hT).h) (le_refl 2) y w₁.2 + (r, 0)) (hτ z))
  forms z hz v := by
    have hz' : (h.parts h0 F.X.hB).val true z ∉ (endSystem δ F.X.hB).pts := fun h1 => hz ((pts_restr ((h.parts h0 F.X.hB).sat true)).2 h1)
    refine eq_tanG_of_eq (W := (h.parts h0 F.X.hB).sys true) (Ψ := emC F.X.L) (Ψ' := emC (F.Xb k).L) rfl (S.withT hT).𝒜 (S'.withT hT').𝒜 (u := fun z => F.X.B.u ((h.parts h0 F.X.hB).val true z)) (h.u_partIso hτ) hz ?_ ?_
    · exact ((mapBundle (S.withT hT).𝒜 (S.withT hT).h).ev_mem_forms _).1.proj hz' v
    · have e1 := evM_res G ha hF S hT k S' hT' ζ (y := τ.φ z) (fun h1 => hz ((hcτ.pts z).2 h1)) (τ.D z v)
      exact e1.trans (congrArg₂ (fun x v => evM (S.withT hT).𝒜 (S.withT hT).h x ((S.withT hT).M.fibre (((partGerm G ha hF).point hys).transferK (F.T.centrePt F.T.mem hys) ζ)) v) (hτ z) (h.tm_partIso hτ z v))

variable {k₁ k₂ : 𝒦} (S₁ : CentreSetup a 𝔉 bp (hyb k₁)) (hT₁ : S₁.T = F.Tb k₁) (S₂ : CentreSetup a 𝔉 bp (hyb k₂)) (hT₂ : S₂.T = F.Tb k₂)

set_option maxHeartbeats 3200000 in
include S hT in
-- the coordinates of the germ are those of the chart
/-- **The restriction from the part `k₁` to a part `k₂` which lies in it.** -/
theorem isRestrPair_parts {σ : (F.Xb k₂).Srf.S → (F.Xb k₁).Srf.S} (hσ : ∀ y, F.e k₁ (σ y) = F.e k₂ y) {h : BuildingData.Agree σ (F.Xb k₂).B (F.Xb k₁).B 0} {h0 : (F.Xb k₁).B.top = 0} {τ : ((h.parts h0 (F.Xb k₁).hB).surf true).Iso (F.Xb k₂).Srf} (hτ : ∀ z, σ (τ.φ z) = (h.parts h0 (F.Xb k₁).hB).val true z)
    (hcτ : CompatOn τ ((h.parts h0 (F.Xb k₁).hB).sys true) (endSystem δ (F.Xb k₂).hB)) (w : F.X.Var 0) (ζ : ↥((partGerm G ha hF).point hys).K) :
    CentreSetup.IsRestrPair (S₁.withT hT₁) (S₂.withT hT₂) σ h h0 τ ((partGerm G ha hF).dgb hyb k₁ w) ((partGerm G ha hF).dgb hyb k₂ w) ((partGerm G ha hF).res hys hyb k₁ ζ) ((partGerm G ha hF).res hys hyb k₂ ζ) where
  vals w₁ hw₁ := by
    have hz' : ∀ z ∉ ((h.parts h0 (F.Xb k₁).hB).sys true).pts, (h.parts h0 (F.Xb k₁).hB).val true z ∉ (endSystem δ (F.Xb k₁).hB).pts := fun z hz h1 => hz ((pts_restr ((h.parts h0 (F.Xb k₁).hB).sat true)).2 h1)
    refine Exists.elim ((S.withT hT).exists_isVarOf_transferT ((partGerm G ha hF).point hys) ((partGerm G ha hF).dg hys w)) fun w₀ hw₀ => Exists.elim ((S₂.withT hT₂).exists_isVarOf_transferT ((partGerm G ha hF).pointb hyb k₂) ((partGerm G ha hF).dgb hyb k₂ w)) fun w' hw' => ?_
    have q₁ := isRestrVar_dg G ha hF S hT k₁ S₁ hT₁ w (w₁ := w₀) (w' := w₁) (by with_reducible exact hw₀) (by with_reducible exact hw₁)
    have q₂ := isRestrVar_dg G ha hF S hT k₂ S₂ hT₂ w (w₁ := w₀) (w' := w') (by with_reducible exact hw₀) (by with_reducible exact hw')
    refine Exists.elim q₁.values fun r₁ hr₁ => Exists.elim q₂.values fun r₂ hr₂ => ⟨w', hw', ⟨r₂ - r₁, fun z hz => ?_⟩, var_of_parts (F.agree k₁).emb h.emb hσ q₁.var q₂.var⟩
    refine eq_tanG_of_eq (W := (h.parts h0 (F.Xb k₁).hB).sys true) (Ψ := emC (F.Xb k₁).L) (Ψ' := emC (F.Xb k₂).L) rfl (S₁.withT hT₁).𝒜 (S₂.withT hT₂).𝒜 (u := fun z => (F.Xb k₁).B.u ((h.parts h0 (F.Xb k₁).hB).val true z)) (h.u_partIso hτ) hz ?_ ?_
    · exact aP_add_shift _ _ (aP_fullEv (S₁.withT hT₁).𝒜 (S₁.withT hT₁).h (le_refl 2) 0 (S₁.withT hT₁).D₀ w₁.2 (hz' z hz)) (r₂ - r₁)
    · exact add_shift_sub (hr₂ (τ.φ z) fun h1 => hz ((hcτ.pts z).2 h1)) (hr₁ _ (hz' z hz)) (congrArg (fun y => fullEv 0 (isMatched_mapBundle (S.withT hT).𝒜 (S.withT hT).h) ((S.withT hT).D₀.fields (S.withT hT).𝒜 (S.withT hT).h) (le_refl 2) y w₀.2) ((hσ _).symm.trans (congrArg (F.e k₁) (hτ z))))
  forms z hz v := by
    have hz' : (h.parts h0 (F.Xb k₁).hB).val true z ∉ (endSystem δ (F.Xb k₁).hB).pts := fun h1 => hz ((pts_restr ((h.parts h0 (F.Xb k₁).hB).sat true)).2 h1)
    refine eq_tanG_of_eq (W := (h.parts h0 (F.Xb k₁).hB).sys true) (Ψ := emC (F.Xb k₁).L) (Ψ' := emC (F.Xb k₂).L) rfl (S₁.withT hT₁).𝒜 (S₂.withT hT₂).𝒜 (u := fun z => (F.Xb k₁).B.u ((h.parts h0 (F.Xb k₁).hB).val true z)) (h.u_partIso hτ) hz ?_ ?_
    · exact ((mapBundle (S₁.withT hT₁).𝒜 (S₁.withT hT₁).h).ev_mem_forms _).1.proj hz' v
    · have e1 := evM_res G ha hF S hT k₂ S₂ hT₂ ζ (y := τ.φ z) (fun h1 => hz ((hcτ.pts z).2 h1)) (τ.D z v)
      have e2 := evM_res G ha hF S hT k₁ S₁ hT₁ ζ (y := (h.parts h0 (F.Xb k₁).hB).val true z) hz' v
      have e3 := tm_of_parts (F.agree k₁).emb h.emb hσ (τ.φ z) (τ.D z v)
      exact e1.trans ((congrArg₂ (fun x v => evM (S.withT hT).𝒜 (S.withT hT).h x ((S.withT hT).M.fibre (((partGerm G ha hF).point hys).transferK (F.T.centrePt F.T.mem hys) ζ)) v) ((hσ _).symm.trans (congrArg (F.e k₁) (hτ z)))
        (e3.symm.trans (congrArg₂ (fun x v => tm (F.Xb k₁).Srf F.X.Srf (F.e k₁) x v) (hτ z) (h.tm_partIso hτ z v)))).trans e2.symm)

end UnionSetup

end SFT
