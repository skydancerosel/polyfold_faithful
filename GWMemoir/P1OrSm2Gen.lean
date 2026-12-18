import GWMemoir.P1OrSmCov

/-!
# Generic tools for the orientation of the smooth chart of `Z_{0,3}(ℙ¹, [ℙ¹])`

Read through the 2021 book, Definition 6.6.12 (p. 224), Theorem 6.6.13 and Definition 6.6.16
(p. 225), Theorem 6.6.18 and the remarks after Theorem 6.6.17 (p. 275).  Nothing here is
special to `ℙ¹`.

* `p1g_ray_wedge_eq_iff`: two bases of a space of dimension `k` span the same ray of `λ` iff
  they have the same orientation.
* `p1g_cont_const`: the continuation in a family of subspaces which contain a fixed linearly
  independent frame carries the ray of the frame to the ray of the frame.
* **`p1g_transport_eq_of_isPush`**: on a path in a good set of the transport `Γ_f` of
  Theorem 6.6.13 which lies in the domain of a chart `c`, the transport is every push-forward in
  `c`, read through `toChartOr` (property (∗) in an arbitrary chart, by `IsPush.transfer`).
* **`p1g_isContinuousOrientation`**: a continuous orientation over an open set inside a good set
  (`IsContOrOn`), read in a chart `c`, is a continuous orientation in the sense of
  Definition 6.6.12 over its intersection with the domain of `c`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Module

noncomputable section

namespace GWMemoir

open Polyfold

/-! ## 1. Rays of wedges of bases -/

section Wedge

variable {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M] {k : ℕ}

/-- **Two bases span the same ray of `λ(M)` iff they have the same orientation.** -/
theorem p1g_ray_wedge_eq_iff (b₁ b₂ : Basis (Fin k) ℝ M) (hk : k = finrank ℝ M) :
    rayOfNeZero ℝ (wedge b₁ hk) (wedge_basis_ne_zero' b₁ hk) =
        rayOfNeZero ℝ (wedge b₂ hk) (wedge_basis_ne_zero' b₂ hk) ↔
      b₁.orientation = b₂.orientation := by
  rw [Basis.orientation_eq_iff_det_pos, ray_eq_iff]
  have h := wedge_eq_det_smul' b₁ b₂ hk
  rw [h]
  have hne : b₁.det b₂ ≠ 0 := (b₁.isUnit_det b₂).ne_zero
  constructor
  · intro hs
    rcases (sameRay_smul_right_iff.1 hs) with h0 | h0
    · exact lt_of_le_of_ne h0 (Ne.symm hne)
    · exact absurd h0 (wedge_basis_ne_zero' b₁ hk)
  · intro hpos
    exact SameRay.sameRay_nonneg_smul_right _ hpos.le

end Wedge

/-! ## 2. Continuation of a constant frame -/

section Cont

variable {Q : Type*} [TopologicalSpace Q] [SimplyConnectedSpace Q] [LocallyPathConnectedSpace Q]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The wedge of a linearly independent frame lying in a member of a family is not zero. -/
lemma p1g_wedge_ne_zero (Λ : SubspaceFamily Q W) (w : Fin Λ.n → W) (q : Q)
    (hw : ∀ j, w j ∈ Λ.L q) (hli : LinearIndependent ℝ w) :
    wedge (fun j => (⟨w j, hw j⟩ : Λ.L q)) (Λ.finrank_eq q).symm ≠ 0 :=
  (wedge_ne_zero_iff (Λ.finrank_eq q).symm).2
    (LinearIndependent.of_comp (Λ.L q).subtype hli)

/-- **The continuation carries the ray of a constant frame to the ray of the frame**: if the
vectors `w₁, …, wₙ` lie in every `Λ_q` and are linearly independent, the continuation from `q₀`
to `q₁` sends `[w₁ ∧ … ∧ wₙ]` to `[w₁ ∧ … ∧ wₙ]`. -/
theorem p1g_cont_const (Λ : SubspaceFamily Q W) (w : Fin Λ.n → W) (hw : ∀ q j, w j ∈ Λ.L q)
    (hli : LinearIndependent ℝ w) (q₀ q₁ : Q) :
    Λ.cont q₀ q₁ (rayOfNeZero ℝ _ (p1g_wedge_ne_zero Λ w q₀ (hw q₀) hli)) =
      rayOfNeZero ℝ _ (p1g_wedge_ne_zero Λ w q₁ (hw q₁) hli) := by
  let ε : Λ.Frame := ⟨univ, isOpen_univ, fun j _ => w j, fun _ => continuousOn_const,
    fun q _ j => hw q j, fun _ _ => hli⟩
  have hεq : ∀ q, ε.wedgeAt q = wedge (fun j => (⟨w j, hw q j⟩ : Λ.L q)) (Λ.finrank_eq q).symm :=
    fun q => ε.wedgeAt_of_mem (mem_univ q)
  let o : LineOrientation Λ.det := ⟨_, ε.isLineOrientation rfl⟩
  have key := Λ.cont_eq o q₀ q₁
  have e : ∀ q, o q = rayOfNeZero ℝ _ (p1g_wedge_ne_zero Λ w q (hw q) hli) := fun q => by
    change rayOfNeZero ℝ (ε.wedgeAt q) _ = _
    congr 1
    exact hεq q
  rw [e q₀, e q₁] at key
  exact key

end Cont

/-! ## 3. The transport of `Γ_f` and push-forwards in an arbitrary chart -/

section Transport

universe u v

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y}
  [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × X)]
  [∀ n : ℕ, ParacompactSpace (pullbackSpace P (Prod.snd : (Fin n → ℝ) × X → X))]
  [∀ k n : ℕ, ParacompactSpace ((Fin k → ℝ) × ((Fin n → ℝ) × X))]
  [∀ k n : ℕ, ParacompactSpace (pullbackSpace (pullbackProj P (Prod.snd : (Fin n → ℝ) × X → X))
    (Prod.snd : (Fin k → ℝ) × ((Fin n → ℝ) × X) → (Fin n → ℝ) × X))]
  (hX : PX.IsTame) (hbump : PX.AdmitsBumpFunctions) (hft : B.IsScFredholmSectionTame f)
  (hsec : B.HasScPlusSectionsThrough)

/-- **Property (∗) in an arbitrary chart**: on an sc-smooth path in a good set `G` of the
transport `Γ_f` (Theorem 6.6.13) which lies in the domain of a chart `c`, the transport is every
push-forward `e` along the path in `c`, read through `toChartOr`.  The push-forward is carried
to the chart of `G` by `IsPush.transfer`. -/
theorem p1g_transport_eq_of_isPush {G : Set X}
    (hG : (orLocalTransport hX hbump hft hsec).Good G) {c : StrongBundleChart PX P}
    (hc : B.IsChart c) {γ : (Fin 1 → ℝ) → X} (hγs : (rnPolyfold 1).IsScSmoothMap PX γ)
    (hγG : ∀ q ∈ Icc (0 : Fin 1 → ℝ) 1, γ q ∈ G)
    (hγc : ∀ q ∈ Icc (0 : Fin 1 → ℝ) 1, γ q ∈ c.φ.source) {x₀ x₁ : X}
    (h₀ : γ (pt1 0) = x₀) (h₁ : γ (pt1 1) = x₁) (hs₀ : x₀ ∈ PX.smoothSet)
    (hs₁ : x₁ ∈ PX.smoothSet) (hx₀ : x₀ ∈ c.φ.source) (hx₁ : x₁ ∈ c.φ.source)
    {e : (chartPtOf c hc hx₀ hs₀).Or f hft.toIsScFredholmSection ≃
      (chartPtOf c hc hx₁ hs₁).Or f hft.toIsScFredholmSection}
    (he : IsPush f hft.toIsScFredholmSection c hc γ hγc h₀ h₁ hx₀ hx₁ hs₀ hs₁ e) :
    (orLocalTransport hX hbump hft hsec).transport γ hγs h₀ h₁ hs₀ hs₁ =
      (toChartOr hft.toIsScFredholmSection hs₀ c hc hx₀).trans
        (e.trans (toChartOr hft.toIsScFredholmSection hs₁ c hc hx₁).symm) := by
  have hf := hft.toIsScFredholmSection
  obtain ⟨c', hc', hGo, hGp⟩ := hG
  have hγ' : ∀ q ∈ Icc (0 : Fin 1 → ℝ) 1, γ q ∈ c'.φ.source := fun q hq => hGp.subset (hγG q hq)
  have hx₀' : x₀ ∈ c'.φ.source := h₀ ▸ hγ' _ (pt1_mem_Icc (left_mem_Icc.2 zero_le_one))
  have hx₁' : x₁ ∈ c'.φ.source := h₁ ▸ hγ' _ (pt1_mem_Icc (right_mem_Icc.2 zero_le_one))
  have he' := IsPush.transfer hc hc' hγs hγc hγ' h₀ h₁ hx₀ hx₁ hx₀' hx₁' hs₀ hs₁ he
  rw [orLocalTransport_transport_eq hX hbump hft hsec hGp hGo hγs hγG h₀ h₁ hs₀ hs₁ hx₀' hx₁'
    he']
  refine Equiv.ext fun a => ?_
  apply (toChartOr hft.toIsScFredholmSection hs₁ c' hc' hx₁').injective
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  rw [toChartOr_eq_orTransfer hft.toIsScFredholmSection hs₀ a hc hc' hx₀ hx₀',
    toChartOr_eq_orTransfer hft.toIsScFredholmSection hs₁ _ hc hc' hx₁ hx₁',
    Equiv.symm_apply_apply, Equiv.apply_symm_apply]

/-- **A continuous orientation over an open part of a good set, read in a chart `c`, is a
continuous orientation in the sense of Definition 6.6.12** over its intersection with the domain
of `c`. -/
theorem p1g_isContinuousOrientation {U G : Set X}
    {o : ∀ y (hy : y ∈ PX.smoothSet), Orx f hft.toIsScFredholmSection y hy}
    (ho : IsContOrOn (orLocalTransport hX hbump hft hsec) U o) (hUG : U ⊆ G)
    (hG : (orLocalTransport hX hbump hft hsec).Good G) {c : StrongBundleChart PX P}
    (hc : B.IsChart c) :
    IsContinuousOrientation f hft.toIsScFredholmSection c hc (U := U ∩ c.φ.source)
      (V := U ∩ c.φ.source) inter_subset_right subset_rfl
      (fun y hy hys => toChartOr hft.toIsScFredholmSection hys c hc hy.2 (o y hys)) := by
  intro γ hγs hγ y₁ y₂ hy₁ hy₂ hs₁ hs₂ h₀ h₁ e he
  have ht := p1g_transport_eq_of_isPush hX hbump hft hsec hG hc hγs
    (fun q hq => hUG (hγ q hq).1) (fun q hq => (hγ q hq).2) h₀ h₁ hs₁ hs₂ hy₁.2 hy₂.2 he
  have hc' := ho.2 γ hγs (fun s hs => (hγ (pt1 s) (pt1_mem_Icc hs)).1) h₀ h₁ hs₁ hs₂
  rw [ht] at hc'
  simp only [Equiv.trans_apply] at hc'
  change e (toChartOr _ hs₁ c hc hy₁.2 (o y₁ hs₁)) = toChartOr _ hs₂ c hc hy₂.2 (o y₂ hs₂)
  rw [← hc', Equiv.apply_symm_apply]

end Transport

/-! ## 4. Continuity of a section of `O_f` along a map -/

section OrTop

universe u₁ v₁

variable {X : Type u₁} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v₁} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y} {hf : B.IsScFredholmSection f} (L : LocalTransport PX fun x hs => Orx f hf x hs)

/-- **Continuity of `z ↦ (g z, o₀(g z))` is local agreement with continuous orientations**: for
a continuous `g : Z → X_∞`, the map `z ↦ (g z, o₀(g z))` into `O_f` (topology of
Theorem 6.6.17) is continuous iff near every `z₀` the values `o₀(g z)` are those of a continuous
orientation `o'` over an open set `U ∋ g z₀`. -/
theorem p1g_continuous_orSec_comp_iff {Z : Type*} [TopologicalSpace Z] {g : Z → PX.SmoothLevel}
    (hg : Continuous g) (o₀ : ∀ y (hy : y ∈ PX.smoothSet), Orx f hf y hy) :
    @Continuous _ _ _ (orTopology L) (fun z => orSec o₀ (g z)) ↔
      ∀ z₀, ∃ (U : Set X) (o' : ∀ y (hy : y ∈ PX.smoothSet), Orx f hf y hy),
        IsContOrOn L U o' ∧ PX.smoothVal (g z₀) ∈ U ∧
          ∀ᶠ z in 𝓝 z₀, o₀ (PX.smoothVal (g z)) (PX.smoothVal_mem _) =
            o' (PX.smoothVal (g z)) (PX.smoothVal_mem _) := by
  let _ : TopologicalSpace (OrSpace f hf) := orTopology L
  constructor
  · intro hc z₀
    obtain ⟨U, o', ho', -, hp⟩ := exists_isContOrOn L (orSec o₀ (g z₀))
    refine ⟨U, o', ho', hp.1, ?_⟩
    filter_upwards [hc.continuousAt ((isOpen_orBasic ho').mem_nhds hp)] with z hz
    exact hz.2
  · intro h
    refine continuous_iff_continuousAt.2 fun z₀ => ?_
    obtain ⟨U, o', ho', hU, hev⟩ := h z₀
    have hUo : IsOpen (PX.smoothVal ⁻¹' U) := ho'.1.preimage PX.continuous_smoothVal
    have h1 : ContinuousAt (orSec o') (g z₀) :=
      (continuousOn_orSec ho').continuousAt (hUo.mem_nhds hU)
    refine (h1.comp hg.continuousAt).congr ?_
    filter_upwards [hev] with z hz
    exact ((orSec_eq_orSec_iff (g z)).2 hz).symm

end OrTop

end GWMemoir
