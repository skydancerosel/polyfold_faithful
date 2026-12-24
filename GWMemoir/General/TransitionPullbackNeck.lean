import GWMemoir.General.TransitionPullback

/-!
# The maps of a good family on the glued surfaces of another one: the necks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, the proof of Theorem 3.13 and Appendix 5.1.

In the notation of `TransitionPullback`, let `x'` be a nodal point of `S'` with `a'_{x'} = 0` at `q₀`.  The inverses
`g_{θ(q)}` map the neck at `x'` into the neck at a nodal point `x` of `S`, in polar coordinates by a family `Ψ` as in
Theorem 5.1, and the map `u_q` has in the neck at `x` an asymptotic constant and a remainder which depend sc-smoothly
on `q`.  Hence so has `V = u_q ∘ g_{θ(q)}` in the neck at `x'`.

## Main results

* `DomainTransition.exists_node`: the nodal point `x`;
* **`DomainTransition.exists_pullMap_neck`**: the form of `V` in the neck.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck GWMemoir.Comp51

noncomputable section

namespace GWMemoir.General

open HolAtlas SmallDiskStructure NearSec

/-- A map into a finite-dimensional space with sc-smooth coordinates, composed with a smooth map. -/
lemma isScSmooth_contDiff_of_coord {X : ScBanach} {U : Set (X 0)} (hU : IsScDomain X U) {V W : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {c : X 0 → V} (hc : ∀ ℓ : V →L[ℝ] ℝ, IsScSmooth (F := ScBanach.const ℝ) U fun x => ℓ (c x))
    {f : V → W} (hf : ContDiff ℝ ∞ f) [CompleteSpace W] : IsScSmooth (F := ScBanach.const W) U fun x => f (c x) := by
  let K : V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ) := (Module.finBasis ℝ V).equivFunL
  have h1 : IsScSmooth (F := ScBanach.const (Fin (Module.finrank ℝ V) → ℝ)) U (fun x => K (c x)) :=
    isScSmooth_const_pi hU fun l => hc ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (Module.finrank ℝ V) => ℝ) l).comp K.toContinuousLinearMap)
  have : FiniteDimensional ℝ ((ScBanach.const W) 0) := inferInstanceAs (FiniteDimensional ℝ W)
  have h2 : IsScSmooth (E := ScBanach.const (Fin (Module.finrank ℝ V) → ℝ)) (F := ScBanach.const W) univ
      fun v => f (K.symm v) :=
    isScSmooth_of_contDiffOn_const_finiteDim (F := ScBanach.const W) (isScDomain_univ _)
      (hf.comp K.symm.contDiff).contDiffOn
  refine IsScSmooth.congr hU (fun x _ => ?_) (IsScSmooth.comp hU (isScDomain_univ _) h2 h1 (mapsTo_univ _ _))
  change f (K.symm (K (c x))) = _
  rw [K.symm_apply_apply]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ} {α α' : StableMap om m 3 (δ 0)}

namespace GoodData

variable {D : GoodData α} {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β}

/-- The reading of `exp_u(η)` at a nodal point. -/
def nodeRead (D : GoodData α) (p : D.ParSp 0) (x : nodalPts α.dom) : E :=
  (D.A.neckPairConst (D.secOf p) x).1 + (D.A.neckPairConst (D.secOf p) x).2

/-- At a nodal point which remains the lifted glued map is `exp_u(η)`. -/
lemma liftMap_node (q : D.params o hβ) {x : nodalPts α.dom} (h0 : (gl q).toPlumbing.at' x = 0) :
    D.liftMap β q.1 x.1 = expMap D.L α.u (D.secOf q.1) x.1 := by
  rw [liftMap, glOn_eq]
  refine preGlue_of_notMem fun x' h1 h2 => h1 ?_
  obtain rfl := SmallDiskStructure.eq_of_mem (disk_subset_cdisk _ _ h2) (self_mem_cdisk x zero_le_one)
  exact h0

lemma expMap_node (q : D.params o hβ) (x : nodalPts α.dom) :
    expMap D.L α.u (D.secOf q.1) x.1 ∈ (D.A.neckQ x).source ∧
      D.A.neckQ x (expMap D.L α.u (D.secOf q.1) x.1) = D.nodeRead q.1 x := by
  have hsm : D.𝒟.SmallOnDisks D.L D.A.neckQ α.u (D.secOf q.1) := by rw [← D.ψ_eq]; exact small_secOf q
  exact hsm.chart_expMap (self_mem_cdisk x zero_le_one)

lemma expMap_partner (q : D.params o hβ) (x : nodalPts α.dom) :
    expMap D.L α.u (D.secOf q.1) (partner x).1 = expMap D.L α.u (D.secOf q.1) x.1 := by
  have h1 : s(x.1, (partner x).1) ∈ α.dom.nodes := pair_mem x
  have h2 : α.u x.1 = α.u (partner x).1 := D.centre.matching _ _ h1
  have h3 : (D.secOf q.1 x.1 : E) = D.secOf q.1 (partner x).1 := D.isMatching_sec _ _ _ h1
  rw [expMap, expMap, vecAt, vecAt, h2, h3]

end GoodData

namespace DomainTransition

open GoodData

variable {D : GoodData α} {D' : GoodData α'} {o : NodeOrder α.dom} {o' : NodeOrder α'.dom}
  {β β' : ℝ → ℝ} {hβ : IsCutoff β} {hβ' : IsCutoff β'}
  {hT : SmallDiskStructure.TorusConstituents α.dom} {hT' : SmallDiskStructure.TorusConstituents α'.dom}
  {q₀ : D.params o hβ} {q₀' : D'.params o' hβ'}
  {Φ₀ : StableMap.Iso (GoodData.fam hT q₀) (GoodData.fam hT' q₀')} {T : DomainTransition hT hT' Φ₀}
  {g : ∀ w, D'.family.𝒟.Glued (T.tgt w).toPlumbing → D.family.𝒟.Glued (T.src w).toPlumbing}
  (hg : T.IsInverse g)
include hg

/-- The nodal point `x'` with `a'_{x'} = 0` at `q` corresponds under `g_{θ(q)}` to a nodal point `x` with `a_x = 0`, and
the same holds for the partners; `V` at `x'` is the value of `exp_u(η)` at `x`. -/
def NodeAt (g : ∀ w, D'.family.𝒟.Glued (T.tgt w).toPlumbing → D.family.𝒟.Glued (T.src w).toPlumbing)
    (q : D.params o hβ) (x' : nodalPts α'.dom) (x : nodalPts α.dom) : Prop :=
  (gl q).toPlumbing.at' x = 0 ∧
    g (T.θ q.1) (D'.family.𝒟.proj (T.tgt (T.θ q.1)).toPlumbing x'.1) =
      D.family.𝒟.proj (T.src (T.θ q.1)).toPlumbing x.1

omit hg in
lemma NodeAt.pullMap {q : D.params o hβ} (hq : q.1 ∈ T.N) {x' : nodalPts α'.dom} {x : nodalPts α.dom}
    (h : NodeAt g q x' x) : T.pullMap g q.1 x'.1 = expMap D.L α.u (D.secOf q.1) x.1 := by
  rw [pullMap_eq hq ((nodal_mem_dom_iff x).2 h.1) h.2, liftMap_node q h.1]

omit hg in
lemma NodeAt.unique {q : D.params o hβ} (hq : q.1 ∈ T.N) {x' : nodalPts α'.dom} {x x₁ : nodalPts α.dom}
    (h : NodeAt g q x' x) (h₁ : NodeAt g q x' x₁) : x = x₁ := by
  have e := src_θ T hq
  have h1 : D.𝒟.proj (T.srcPar q.1).toPlumbing x.1 = D.𝒟.proj (T.srcPar q.1).toPlumbing x₁.1 := h.2.symm.trans h₁.2
  rw [e] at h1
  exact Subtype.ext ((proj_nodal_eq_iff h.1 ((nodal_mem_dom_iff x₁).2 h₁.1)).1 h1)

/-- **The nodal points** at `q` near a given parameter. -/
theorem exists_node {p₀ : D.params o hβ} (hp₀ : p₀.1 ∈ T.N) (x' : nodalPts α'.dom)
    (h0 : (T.tgt (T.θ p₀.1)).toPlumbing.at' x' = 0) : ∃ x : nodalPts α.dom, NodeAt g p₀ x' x ∧
      NodeAt g p₀ (partner x') (partner x) ∧ ∀ᶠ p in 𝓝 p₀.1, ∀ q : D.params o hβ, q.1 = p → q.1 ∈ T.N →
        (T.tgt (T.θ q.1)).toPlumbing.at' x' = 0 → NodeAt g q x' x := by
  obtain ⟨x, h1, h2⟩ := (T.smoothIsoAt_θ hg hp₀).nodes' x' h0
  have hs : ∀ {q : D.params o hβ}, q.1 ∈ T.N → ∀ y : nodalPts α.dom, (T.src (T.θ q.1)).toPlumbing.at' y = 0 →
      (gl q).toPlumbing.at' y = 0 := fun hq y h => by rw [← src_θ T hq]; exact h
  refine ⟨x, ⟨hs hp₀ _ h1.at_eq', h1.node⟩, ⟨hs hp₀ _ h2.at_eq', h2.node⟩, ?_⟩
  obtain ⟨A, B, U, ρ, hρ, -, -, -, -, -, -, h⟩ := h1
  filter_upwards [h] with p hp q hqp hq h3
  subst hqp
  have h4 := (hp.2 0 (by simpa using hρ) fun h1 => absurd h3 h1).2.2.2
  exact ⟨hs hq _ (hp.1.trans (by rw [h3, zero_mul])), by
    have e : D'.family.𝒟.pt x' 0 = x'.1 := D'.family.𝒟.pt_zero x'
    rw [e] at h4
    simpa [neckFactor] using h4⟩

variable {X : ScBanach} {N : Set (X 0)} (hN : IsOpen N) {x₀ : X 0} (hx₀ : x₀ ∈ N)
  {q : X 0 → D.params o hβ} (hq : IsScSmooth N fun z => (q z).1) (hqN : ∀ z ∈ N, (q z).1 ∈ T.N)

include hN hx₀ hq hqN in
/-- **The form of `V` in the neck at `x'`.** -/
theorem exists_pullMap_neck {x' : nodalPts α'.dom} {x : nodalPts α.dom} (hx : NodeAt g (q x₀) x' x)
    (h0 : (T.tgt (T.θ (q x₀).1)).toPlumbing.at' x' = 0)
    (hs : expMap D.L α.u (D.secOf (q x₀).1) x.1 ∈ (D'.A.neckQ x').source) :
    ∃ N₁ : Set (X 0), IsOpen N₁ ∧ x₀ ∈ N₁ ∧ N₁ ⊆ N ∧
      IsScSmooth (F := ScBanach.const E) N₁ (fun z => D'.A.neckQ x' (expMap D.L α.u (D.secOf (q z).1) x.1)) ∧
      ∃ T₁ : ℝ, 1 ≤ T₁ ∧ ∃ H : X 0 → ℝ × ℝ → E, IsScCyl δ D'.centre.pos.le D'.centre.mono 3 N₁ H ∧ ∀ z ∈ N₁,
        (∀ p : ℝ × ℝ, T₁ < p.1 → ((T.tgt (T.θ (q z).1)).toPlumbing.at' x' ≠ 0 →
          p.1 < radius ((T.tgt (T.θ (q z).1)).toPlumbing.at' x') / 2 + 2) →
          T.pullMap g (q z).1 (D'.A.neckPt x' p) ∈ (D'.A.neckQ x').source ∧
          D'.A.neckQ x' (T.pullMap g (q z).1 (D'.A.neckPt x' p)) =
            D'.A.neckQ x' (expMap D.L α.u (D.secOf (q z).1) x.1) + H z p) ∧
        ((T.tgt (T.θ (q z).1)).toPlumbing.at' x' = 0 →
          T.pullMap g (q z).1 x' ∈ (D'.A.neckQ x').source ∧
          D'.A.neckQ x' (T.pullMap g (q z).1 x') = D'.A.neckQ x' (expMap D.L α.u (D.secOf (q z).1) x.1)) := by
  have hqN₀ := hqN x₀ hx₀
  have hqc : ContinuousAt (fun z => (q z).1) x₀ := (continuousOn_of_isScSmooth hq).continuousAt (hN.mem_nhds hx₀)
  -- the node and the polar form
  obtain ⟨x₁, -, -, hnode⟩ := exists_node hg hqN₀ x' h0
  have ex₁ : x₁ = x := by
    have := (hnode.self_of_nhds (q x₀) rfl hqN₀ h0)
    exact this.unique hqN₀ hx
  subst ex₁
  obtain ⟨x₂, h20, h21, -, O, Ψ, M, S₀, hS₀, hθO, hΨ, hpol⟩ := T.exists_neck_polar hg hqN₀ x' h0
  have ex₂ : x₂ = x₁ := NodeAt.unique hqN₀ (g := g) (q := q x₀) (x' := x')
    ⟨by rw [← src_θ T hqN₀]; exact h20, h21⟩ hx
  subst ex₂
  obtain ⟨Md, hMd⟩ := hΨ.disp _ hθO
  -- the change of the charts
  set c : X 0 → E := fun z => D.nodeRead (q z).1 x₂ with hc
  obtain ⟨hv1, hv2⟩ := expMap_node (q x₀) x₂
  have hψ := D.A.neckQ_mem x₂
  have hψ' := D'.A.neckQ_mem x'
  have htar : (D.A.neckQ x₂).target = univ := D.isGluingData.onto x₂
  have hsymm : ∀ v, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (D.A.neckQ x₂).symm v := fun v =>
    (contMDiffOn_symm_of_mem_maximalAtlas hψ).contMDiffAt ((D.A.neckQ x₂).open_target.mem_nhds (by rw [htar]; trivial))
  have hc₀ : (D.A.neckQ x₂).symm (c x₀) = expMap D.L α.u (D.secOf (q x₀).1) x₂.1 := by
    rw [hc]; change (D.A.neckQ x₂).symm (D.nodeRead _ _) = _
    rw [← hv2, (D.A.neckQ x₂).left_inv hv1]
  have hgood : ∀ᶠ v in 𝓝 (c x₀), (D.A.neckQ x₂).symm v ∈ (D'.A.neckQ x').source :=
    (hsymm (c x₀)).continuousAt.eventually ((D'.A.neckQ x').open_source.mem_nhds (by rw [hc₀]; exact hs))
  obtain ⟨τ, hτ, hτe⟩ := exists_contDiff_eventuallyEq (f := fun v => D'.A.neckQ x' ((D.A.neckQ x₂).symm v)) (c := c x₀) (by
    filter_upwards [hgood] with v hv
    exact (ContMDiffAt.comp v (contMDiffAt_of_mem_maximalAtlas hψ' hv) (hsymm v)).contDiffAt)
  -- the pairs in the neck
  let Sg : E × E →L[ℝ] E := ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E
  have hO : {P : E × E | (D.A.neckQ x₂).symm (Sg P) ∈ (D'.A.neckQ x').source ∧
      τ (Sg P) = D'.A.neckQ x' ((D.A.neckQ x₂).symm (Sg P))} ∈ 𝓝 (D.A.neckPairConst (D.secOf (q x₀).1) x₂) :=
    (Sg.continuous.continuousAt (x := D.A.neckPairConst (D.secOf (q x₀).1) x₂)).eventually (hgood.and hτe)
  obtain ⟨s₀, hs₀, hpair⟩ := eventually_pair_mem hN hx₀ hq hx.1 M hO
  have hinc := isScSmooth_incE hN hq
  have hcc : ContinuousAt c x₀ := by
    have h1 : ContinuousAt (fun z => D.incE (q z).1.2.2) x₀ :=
      (D.incE.continuous.comp (continuous_snd.comp continuous_snd)).continuousAt.comp (f := fun z => (q z).1) hqc
    exact Sg.continuous.continuousAt.comp (ContinuousAt.comp
      (g := fun v => D.A.neckPairConst (D.centre.sec v) x₂) (f := fun z => D.incE (q z).1.2.2)
      (continuousAt_neckPairConst D.centre x₂ _) h1)
  have hθc : ContinuousAt (fun z => T.θ (q z).1) x₀ :=
    ContinuousAt.comp (g := T.θ) (f := fun z => (q z).1) (T.continuousAt_θ hqN₀) hqc
  -- the neighbourhood
  obtain ⟨N₁, hN₁s, hN₁, hx₁⟩ := _root_.mem_nhds_iff.1 (Filter.inter_mem (Filter.inter_mem
    (Filter.inter_mem (hN.mem_nhds hx₀) hpair) (Filter.inter_mem (hqc.eventually hpol) (hqc.eventually hnode)))
    (Filter.inter_mem (hcc.eventually (hgood.and hτe)) (Filter.inter_mem (hθc.eventually hMd)
      (hθc.eventually (hΨ.isOpen.mem_nhds hθO)))))
  have hsub : N₁ ⊆ N := fun z hz => (hN₁s hz).1.1.1
  have hdm := isScDomain_open (X := X) hN₁
  have hdN := isScDomain_open (X := X) hN
  have hinc₁ := IsScSmooth.of_subset hdm hsub hinc
  have hccoord : ∀ ℓ : E →L[ℝ] ℝ, IsScSmooth (F := ScBanach.const ℝ) N₁ fun z => ℓ (c z) := fun ℓ =>
    isScSmooth_neckPairConst D.centre hdm hinc₁ x₂ (ℓ.comp Sg)
  have hγ : ∀ z ∈ N₁, D'.A.neckQ x' (expMap D.L α.u (D.secOf (q z).1) x₂.1) = τ (c z) := fun z hz => by
    rw [(hN₁s hz).2.1.2]
    change _ = D'.A.neckQ x' ((D.A.neckQ x₂).symm (D.nodeRead (q z).1 x₂))
    rw [← (expMap_node (q z) x₂).2, (D.A.neckQ x₂).left_inv (expMap_node (q z) x₂).1]
  have hθs : IsScSmooth (F := ScBanach.const T.B) N₁ fun z => T.θ (q z).1 :=
    IsScSmooth.of_subset hdm hsub (IsScSmooth.comp hdN (isScDomain_open T.isOpen_N) T.smooth_θ hq hqN)
  -- the remainder
  set T₀ : ℝ := max 1 (max S₀ (s₀ + Md)) with hT₀
  have hW := IsScCyl.wideGlue (β := β) hβ hdm (IsScSmooth.of_subset hdm hsub (isScSmooth_glAt hN hq (nodeOf x₂)))
    (fun z _ => (gl (q z)).2 _) (isScCyl_neckPairRem D.centre hdm hinc₁ x₂)
    (isScCyl_neckPairRem D.centre hdm hinc₁ (partner x₂)) (fun z _ s t => neckPairRem_periodic _ s t) M
  have hW' := ((hW.compCyl hdm (fun z _ s t => wideGlue_periodic (neckPairRem_periodic x₂)
    (neckPairRem_periodic (partner x₂)) s t) hθs (fun z hz => (hN₁s hz).2.2.2) hΨ).clm Sg).mulS hdm
      (cbdd_translate cbdd_step T₀)
  obtain ⟨G, hG, hGe⟩ := exists_hadamard hτ
  let Dg : E × E →L[ℝ] E × E := Sg.prod Sg
  have hH := IsScCyl.subst₃ hdm hG (c := fun z => (c z, c z)) (fun ℓ =>
    isScSmooth_neckPairConst D.centre hdm hinc₁ x₂ (ℓ.comp Dg)) (hW'.clm (ContinuousLinearMap.inl ℝ E E)) hW'
  refine ⟨N₁, hN₁, hx₁, hsub, ?_, T₀ + 1, by linarith [le_max_left 1 (max S₀ (s₀ + Md))], _, hH, fun z hz => ⟨?_, ?_⟩⟩
  · exact IsScSmooth.congr hdm (fun z hz => (hγ z hz).symm) (isScSmooth_contDiff_of_coord hdm hccoord hτ)
  · intro p hp hp2
    obtain ⟨⟨⟨hzN, k1⟩, k2, k3⟩, k4, k5, k6⟩ := hN₁s hz
    have hzT := hqN z hzN
    have hp0 : S₀ < p.1 := by
      have := le_max_right 1 (max S₀ (s₀ + Md)); have := le_max_left S₀ (s₀ + Md); linarith
    have hp1 : s₀ + Md < p.1 := by
      have := le_max_right 1 (max S₀ (s₀ + Md)); have := le_max_right S₀ (s₀ + Md); linarith
    obtain ⟨b1, b2, b3, b4⟩ := k2 p hp0 fun h => by
      rw [← radius_at h]; exact hp2 h
    set p' := Ψ (T.θ (q z).1, p) with hp'
    have e := src_θ T hzT
    have b2' : (gl (q z)).toPlumbing.at' x₂ ≠ 0 → p'.1 ≤ neckLen (q z) x₂ / 2 + M := by
      rw [neckLen, ← e]; exact b2
    have b3' : D.A.neckPt x₂ p' ∈ D.𝒟.dom (gl (q z)).toPlumbing := by rw [← e]; exact b3
    have hp's : s₀ ≤ p'.1 := by linarith [(abs_le.1 (k5 p)).1]
    obtain ⟨d1, d2⟩ := chart_liftMap (q z) (neckPt_mem_disk b1).1 b3'
    have d3 := pair_on_neck (q := q z) (x := x₂) (M := M) (p := p') b1 fun h => ⟨b2' h, by linarith [k1.1 h]⟩
    obtain ⟨d4, d5⟩ := k1.2 p' hp's b2'
    have hstep : Real.smoothTransition (p.1 - T₀) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    have d6 : D.A.neckQ x₂ (D.liftMap β (q z).1 (D.A.neckPt x₂ p')) = Sg (D.A.neckPairConst (D.secOf (q z).1) x₂ +
        General.wideGlue β M ((gl (q z)).1 (nodeOf x₂)) (D.A.neckPairRem (D.secOf (q z).1) x₂)
          (D.A.neckPairRem (D.secOf (q z).1) (partner x₂)) p') := by
      rw [d2, ← d3]; rfl
    have d7 : T.pullMap g (q z).1 (D'.A.neckPt x' p) = (D.A.neckQ x₂).symm (Sg (D.A.neckPairConst (D.secOf (q z).1) x₂ +
        General.wideGlue β M ((gl (q z)).1 (nodeOf x₂)) (D.A.neckPairRem (D.secOf (q z).1) x₂)
          (D.A.neckPairRem (D.secOf (q z).1) (partner x₂)) p')) := by
      rw [← d6, (D.A.neckQ x₂).left_inv d1]
      exact pullMap_eq hzT b3' b4.symm
    rw [d7]
    refine ⟨d4, ?_⟩
    rw [← d5, hγ z hz, map_add]
    have d8 := hGe (c z + Sg (General.wideGlue β M ((gl (q z)).1 (nodeOf x₂)) (D.A.neckPairRem (D.secOf (q z).1) x₂)
          (D.A.neckPairRem (D.secOf (q z).1) (partner x₂)) p')) (c z)
    rw [add_sub_cancel_left] at d8
    have d9 : Sg (D.A.neckPairConst (D.secOf (q z).1) x₂) = c z := rfl
    rw [d9, eq_add_of_sub_eq' d8]
    simp only [hstep, one_smul, ContinuousLinearMap.inl_apply, Prod.mk_add_mk, add_zero]
    rfl
  · intro h
    obtain ⟨⟨⟨hzN, -⟩, -, k3⟩, k4, -, -⟩ := hN₁s hz
    have hzT := hqN z hzN
    have h1 := (k3 (q z) rfl hzT h).pullMap hzT
    refine ⟨?_, by rw [h1]⟩
    rw [h1]
    have h2 : (D.A.neckQ x₂).symm (c z) = expMap D.L α.u (D.secOf (q z).1) x₂.1 := by
      change (D.A.neckQ x₂).symm (D.nodeRead _ _) = _
      rw [← (expMap_node (q z) x₂).2, (D.A.neckQ x₂).left_inv (expMap_node (q z) x₂).1]
    rw [← h2]; exact k4.1

end DomainTransition

end GWMemoir.General
