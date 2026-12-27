import SFT.Building.MovedGerm

/-!
# Lifts of a germ of isomorphisms on a compact part of the core

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.19; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 10 and Section 17.

Theorem 2.19 of the memoir takes any noded surface `S'` with small discs, any smooth family `(b, k, σ)` of gluing parameters, almost complex structures and points on it, and gives isomorphisms onto the
members of a uniformizing family. Here are two facts about such germs.

* `apply_point_of_germ`: the point `σ_i` goes to the marked point `i`, near `t₀`.
* **`exists_compactLift`**: maps `f_w : S_{c(w)} → S'_{c'(w)}` which are smooth in lifts near `w₀`, with `c'(w₀) = 0`, have on a compact part of the core of `S` one lift `θ(w, p) ∈ S'`, smooth in both
  variables, which stays off the discs of a radius `ρ > 0` and is unique with this property.
* `intertwines_lift`: lifts of isomorphisms are holomorphic.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General SmallDiskStructure

noncomputable section

namespace SFT

/-! ## 1. The points -/

section Points

variable {L : Type} {α : MarkedSurface L} {F : LocalFamily α} {X : NodalSurface 0} {𝒟 : SmallDiskStructure X}

/-- **`φ_t[σ_i] = [i]`** for all `t` near `t₀`, if this holds at `t₀`. -/
theorem apply_point_of_germ [Finite α.marks] {μ : DomainPar 𝒟 α.marks → F.O} {φ : ∀ t : DomainPar 𝒟 α.marks, 𝒟.Glued (GluingProfile.exponential.par t.1) → F.𝒟.Glued (F.c .exponential (μ t))}
    {t₀ : DomainPar 𝒟 α.marks} (hs : ∀ᶠ t in 𝓝 t₀, IsSmoothGermAt .exponential (markLabel α) F μ φ t) (hg : GoodPoints .exponential t₀)
    (h0 : ∀ i, φ t₀ (𝒟.proj (GluingProfile.exponential.par t₀.1) (t₀.2.2 i)) = F.𝒟.proj (F.c .exponential (μ t₀)) i.1) :
    ∀ᶠ t in 𝓝 t₀, ∀ i, φ t (𝒟.proj (GluingProfile.exponential.par t.1) (t.2.2 i)) = F.𝒟.proj (F.c .exponential (μ t)) i.1 := by
  refine eventually_all.2 fun i => ?_
  have hiu : i.1 ∉ F.𝒟.union := fun h => disjoint_left.1 F.off_marks h i.2
  obtain ⟨Φ, a1, a2, a3⟩ := hs.self_of_nhds.coreContinuousAt (t₀.2.2 i) (hg.mem_dom i) (hg.not_nodal i)
  have key : ∀ {c : PlumbingPar α.X} {p q : α.X.S}, p ∉ F.𝒟.union → p ∈ F.𝒟.dom c → q ∈ F.𝒟.dom c → F.𝒟.proj c p = F.𝒟.proj c q → p = q := fun hp hpd hqd h => by
    rcases (proj_eq_iff hpd hqd).1 h with h | ⟨x, h⟩
    · exact h
    · exact absurd (mem_union.2 ⟨x, disk_subset_cdisk _ _ h.2.1⟩) hp
  have b0 : Φ (t₀, t₀.2.2 i) = i.1 := by
    obtain ⟨b1, b2⟩ := a3.self_of_nhds
    exact (key hiu (F.marks_dom .exponential _ i.2) b1 (b2.trans (h0 i)).symm).symm
  have hι : ContinuousAt (fun t : DomainPar 𝒟 α.marks => (t, t.2.2 i)) t₀ :=
    continuousAt_id.prodMk ((continuous_apply i).comp (continuous_snd.comp continuous_snd)).continuousAt
  have hΦ : ContinuousAt (fun t : DomainPar 𝒟 α.marks => Φ (t, t.2.2 i)) t₀ := ContinuousAt.comp (f := fun t : DomainPar 𝒟 α.marks => (t, t.2.2 i)) a1 hι
  have hN : F.𝒟.unionᶜ ∩ (α.marks \ {i.1})ᶜ ∈ 𝓝 (Φ (t₀, t₀.2.2 i)) := by
    rw [b0]
    exact inter_mem (isClosed_union.isOpen_compl.mem_nhds hiu) ((((toFinite α.marks).subset sdiff_subset).isClosed).isOpen_compl.mem_nhds fun h => h.2 rfl)
  filter_upwards [hΦ.eventually hN, hι.eventually a3, hs] with t c1 c2 c3
  obtain ⟨χ, hχ⟩ := c3.iso
  have c4 : φ t (𝒟.proj (GluingProfile.exponential.par t.1) (t.2.2 i)) ∈ (F.surf .exponential (μ t)).P (markLabel α i) := by
    have d1 : 𝒟.proj (GluingProfile.exponential.par t.1) (t.2.2 i) ∈ (domSurf .exponential (markLabel α) t).P (markLabel α i) :=
      mem_image_of_mem _ (mem_image_of_mem _ rfl)
    have d2 := (χ.2 (markLabel α i)).subset (mem_image_of_mem _ d1)
    exact (hχ _) ▸ d2
  obtain ⟨m, hm, c5⟩ := c4
  have hm' : m ∈ α.marks := mem_iUnion_of_mem _ hm
  have c6 : Φ (t, t.2.2 i) = m := key c1.1 c2.1 (F.marks_dom .exponential _ hm') (c2.2.trans c5.symm)
  have c7 : m = i.1 := by
    by_contra hne
    exact c1.2 (c6 ▸ ⟨hm', hne⟩)
  exact c5.symm.trans (congrArg _ c7)

end Points

/-! ## 2. Lifts on a compact set -/

section Lift

variable {X Y : NodalSurface 0} {𝒟 : SmallDiskStructure X} {𝒟' : SmallDiskStructure Y}

/-- Two representatives off the discs of radius `ρ` are equal if the gluing constants are smaller than `ρ²`. -/
theorem eq_of_off {c : PlumbingPar Y} {ρ : ℝ} (hρ : 0 < ρ) (hc : ∀ x, ‖c.at' x‖ < ρ ^ 2) {s s' : Y.S} (h : s ∈ 𝒟'.dom c) (h' : s' ∈ 𝒟'.dom c) (he : 𝒟'.proj c s = 𝒟'.proj c s')
    (ho : ∀ x, s ∉ 𝒟'.cdisk x ρ) (ho' : ∀ x, s' ∉ 𝒟'.cdisk x ρ) : s = s' := by
  rcases (proj_eq_iff h h').1 he with h3 | ⟨x, h3⟩
  · exact h3
  · exfalso
    have a1 : ρ < ‖𝒟'.chart x s‖ := not_le.1 fun h => ho x ⟨h3.2.1.1, h⟩
    have a2 : ρ < ‖𝒟'.chart (partner x) s'‖ := not_le.1 fun h => ho' (partner x) ⟨h3.2.2.1.1, h⟩
    have a3 := congrArg norm h3.2.2.2
    rw [norm_mul] at a3
    have a4 := hc x
    rw [← a3] at a4
    nlinarith

/-- A point which is not nodal lies off all small discs. -/
theorem exists_off {s : Y.S} (hs : s ∉ nodalPts Y) : ∃ ρ : ℝ, (0 < ρ ∧ ρ ≤ 1) ∧ ∀ x, s ∉ 𝒟'.cdisk x ρ := by
  have := (finite_nodalPts Y).to_subtype
  have h1 : ∀ x : nodalPts Y, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), s ∉ 𝒟'.cdisk x ρ := fun x => by
    by_cases h : s ∈ (𝒟'.chart x).source
    · have h2 : 𝒟'.chart x s ≠ 0 := fun h0 => hs (by
        have h3 : s = x.1 := (𝒟'.chart x).injOn h (self_mem_cdisk (𝒟 := 𝒟') x zero_le_one).1 (h0.trans (𝒟'.zero x).symm)
        exact h3 ▸ x.2)
      filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (norm_pos_iff.2 h2))] with ρ hρ hy' using absurd hy'.2 (not_le.2 hρ)
    · exact Eventually.of_forall fun ρ hy' => h hy'.1
  obtain ⟨ρ, h2, h3⟩ := ((eventually_all.2 h1).and (Ioc_mem_nhdsGT (zero_lt_one' ℝ))).exists
  exact ⟨ρ, h3, h2⟩

theorem isOpen_off {ρ : ℝ} (hρ : ρ ≤ 1) : IsOpen {s : Y.S | ∀ x, s ∉ 𝒟'.cdisk x ρ} := by
  have := (finite_nodalPts Y).to_subtype
  have h2 : IsOpen (⋂ x, (𝒟'.cdisk x ρ)ᶜ) := isOpen_iInter_of_finite fun x => (isClosed_cdisk x hρ).isOpen_compl
  have h3 : {s : Y.S | ∀ x, s ∉ 𝒟'.cdisk x ρ} = ⋂ x, (𝒟'.cdisk x ρ)ᶜ := Set.ext fun y => ⟨fun h => mem_iInter.2 h, fun h => mem_iInter.1 h⟩
  rw [h3]; exact h2

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {c : W → PlumbingPar X} {c' : W → PlumbingPar Y} {f : ∀ w, 𝒟.Glued (c w) → 𝒟'.Glued (c' w)} {w₀ : W}

/-- **One lift on a compact part of the core.** The maps `f_w` have smooth lifts near `w₀`, and `c'(w₀) = 0`. Then there are `ρ > 0` and `θ : W × S → S'` such that for all `w` near `w₀` and all `p` in the
compact set `C`: `θ` is smooth near `(w, p)`, `θ(w, p)` represents `f_w[p]`, lies off the discs of radius `ρ`, and is the only such point. -/
theorem exists_compactLift (h : SmoothLiftsAt 𝒟 𝒟' id c c' f w₀) (hc : ContinuousAt c w₀) (hc' : ContinuousAt c' w₀) (hz : ∀ x, (c' w₀).at' x = 0) {C : Set X.S} (hC : IsCompact C)
    (hd : ∀ p ∈ C, p ∈ 𝒟.dom (c w₀) ∧ p ∉ nodalPts X) :
    ∃ ρ : ℝ, (0 < ρ ∧ ρ ≤ 1) ∧ ∃ θ : W × X.S → Y.S,
      (∀ᶠ w in 𝓝 w₀, ∀ p ∈ C, ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ θ (w, p) ∧ p ∈ 𝒟.dom (c w) ∧
        (∀ᶠ q in 𝓝 p, θ (w, q) ∈ 𝒟'.dom (c' w) ∧ 𝒟'.proj (c' w) (θ (w, q)) = f w (𝒟.proj (c w) q)) ∧ ∀ x, θ (w, p) ∉ 𝒟'.cdisk x ρ) ∧
      ∀ᶠ w in 𝓝 w₀, ∀ p, ∀ s ∈ 𝒟'.dom (c' w), 𝒟'.proj (c' w) s = f w (𝒟.proj (c w) p) → (∀ x, s ∉ 𝒟'.cdisk x ρ) → θ (w, p) = s := by
  classical
  let Loc : ℝ → X.S → Prop := fun ρ p₀ => ∃ Φ : W × X.S → Y.S, ∀ᶠ z in 𝓝 (w₀, p₀), ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Φ z ∧
    (Φ z ∈ 𝒟'.dom (c' z.1) ∧ 𝒟'.proj (c' z.1) (Φ z) = f z.1 (𝒟.proj (c z.1) z.2)) ∧ ∀ x, Φ z ∉ 𝒟'.cdisk x ρ
  have hoff : ∀ {ρ ρ' : ℝ}, ρ' ≤ ρ → ∀ {s : Y.S}, (∀ x, s ∉ 𝒟'.cdisk x ρ) → ∀ x, s ∉ 𝒟'.cdisk x ρ' := fun h s hs x hx => hs x ⟨hx.1, hx.2.trans h⟩
  have key : ∃ ρ : ℝ, (0 < ρ ∧ ρ ≤ 1) ∧ ∀ x ∈ C, Loc ρ x := by
    refine hC.induction_on (p := fun T => ∃ ρ : ℝ, (0 < ρ ∧ ρ ≤ 1) ∧ ∀ x ∈ T, Loc ρ x) ⟨1, ⟨one_pos, le_rfl⟩, fun _ h => h.elim⟩ ?_ ?_ ?_
    · rintro s t hst ⟨ρ, h1, h2⟩; exact ⟨ρ, h1, fun x hx => h2 x (hst hx)⟩
    · rintro s t ⟨ρ, h1, h2⟩ ⟨ρ', h1', h2'⟩
      refine ⟨min ρ ρ', ⟨lt_min h1.1 h1'.1, (min_le_left _ _).trans h1.2⟩, ?_⟩
      rintro x (hx | hx)
      · obtain ⟨Φ, h⟩ := h2 x hx; exact ⟨Φ, h.mono fun z a => ⟨a.1, a.2.1, hoff (min_le_left _ _) a.2.2⟩⟩
      · obtain ⟨Φ, h⟩ := h2' x hx; exact ⟨Φ, h.mono fun z a => ⟨a.1, a.2.1, hoff (min_le_right _ _) a.2.2⟩⟩
    · intro p₀ hp₀
      obtain ⟨Φ, a1, a2, a3⟩ := h p₀ (hd p₀ hp₀).1 (hd p₀ hp₀).2
      obtain ⟨ρ, hρ, a4⟩ := exists_off (𝒟' := 𝒟') a2
      have a1' : ∀ᶠ z in 𝓝 (w₀, p₀), ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Φ z := a1
      have a5 : ∀ᶠ z in 𝓝 (w₀, p₀), ∀ x, Φ z ∉ 𝒟'.cdisk x ρ := a1'.self_of_nhds.continuousAt.eventually ((isOpen_off hρ.2).mem_nhds a4)
      have a6 := ((a1'.and a3).and a5).eventually_nhds
      have a7 : ∀ᶠ p in 𝓝 p₀, ∀ᶠ z in 𝓝 (w₀, p), _ := ((Continuous.prodMk_right w₀).tendsto p₀).eventually a6
      exact ⟨_, mem_nhdsWithin_of_mem_nhds a7, ρ, hρ, fun x hx => ⟨Φ, hx.mono fun z h => ⟨h.1.1, h.1.2, h.2⟩⟩⟩
  obtain ⟨ρ, hρ, hloc⟩ := key
  have hne : Nonempty Y.S := by
    obtain ⟨q⟩ : Nonempty (Quot fun x y : Y.S => s(x, y) ∈ Y.nodes) := Y.connected.toNonempty
    exact ⟨q.out⟩
  let L : W → X.S → Y.S → Prop := fun w p s => (s ∈ 𝒟'.dom (c' w) ∧ 𝒟'.proj (c' w) s = f w (𝒟.proj (c w) p)) ∧ ∀ x, s ∉ 𝒟'.cdisk x ρ
  let θ : W × X.S → Y.S := fun z => if h : ∃ s, L z.1 z.2 s then h.choose else hne.some
  have hsmall : ∀ᶠ w in 𝓝 w₀, ∀ x, ‖(c' w).at' x‖ < ρ ^ 2 := by
    have := (finite_nodalPts Y).to_subtype
    refine eventually_all.2 fun x => ?_
    have h2 := (((PlumbingPar.continuous_at' x).norm.continuousAt).comp hc').tendsto
    refine h2.eventually (gt_mem_nhds ?_)
    change ‖(c' w₀).at' x‖ < _
    rw [hz, norm_zero]; exact pow_pos hρ.1 2
  have huniq : ∀ᶠ w in 𝓝 w₀, ∀ p s, L w p s → θ (w, p) = s := by
    filter_upwards [hsmall] with w hw p s h1
    have h : ∃ s, L w p s := ⟨s, h1⟩
    change (if h : ∃ s, L w p s then h.choose else hne.some) = s
    rw [dif_pos h]
    exact eq_of_off hρ.1 hw h.choose_spec.1.1 h1.1.1 (h.choose_spec.1.2.trans h1.1.2.symm) h.choose_spec.2 h1.2
  refine ⟨ρ, hρ, θ, ?_, huniq.mono fun w h p s h1 h2 h3 => h p s ⟨⟨h1, h2⟩, h3⟩⟩
  refine hC.eventually_forall_of_forall_eventually (P := fun w p => ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ θ (w, p) ∧ p ∈ 𝒟.dom (c w) ∧
      (∀ᶠ q in 𝓝 p, θ (w, q) ∈ 𝒟'.dom (c' w) ∧ 𝒟'.proj (c' w) (θ (w, q)) = f w (𝒟.proj (c w) q)) ∧ ∀ x, θ (w, p) ∉ 𝒟'.cdisk x ρ) fun p₀ hp₀ => ?_
  obtain ⟨Φ, h⟩ := hloc p₀ hp₀
  have h2 : ∀ᶠ z in 𝓝 (w₀, p₀), θ z = Φ z := by
    filter_upwards [h, (continuous_fst.tendsto (w₀, p₀)).eventually huniq] with z a1 a2 using a2 _ _ a1.2
  have h3 : ∀ᶠ z : W × X.S in 𝓝 (w₀, p₀), z.2 ∈ 𝒟.dom (c z.1) := by
    have h4 : ContinuousAt (fun z : W × X.S => (c z.1, z.2)) (w₀, p₀) := (ContinuousAt.comp (f := Prod.fst) (g := c) (x := (w₀, p₀)) hc continuousAt_fst).prodMk continuousAt_snd
    exact (h4.eventually (isOpen_dom_family.mem_nhds (hd p₀ hp₀))).mono fun z h => h.1
  filter_upwards [h.eventually_nhds, h2.eventually_nhds, h3] with z a1 a2 a3
  have a4 : θ z = Φ z := a2.self_of_nhds
  refine ⟨a1.self_of_nhds.1.congr_of_eventuallyEq a2, a3, ?_, by rw [show θ (z.1, z.2) = Φ z from a4]; exact a1.self_of_nhds.2.2⟩
  have h5 : Tendsto (fun q => (z.1, q)) (𝓝 z.2) (𝓝 z) := (Continuous.prodMk_right z.1).tendsto z.2
  filter_upwards [h5.eventually a1, h5.eventually a2] with q b1 b2
  rw [b2]; exact b1.2.1

/-- **A lift of an isomorphism is holomorphic.** -/
theorem intertwines_lift {c : PlumbingPar X} {c' : PlumbingPar Y} {k : AlmostComplexStructure E2 X.S} {k' : AlmostComplexStructure E2 Y.S} (hk : 𝒟.AgreesOn k) (hk' : 𝒟'.AgreesOn k')
    {f : 𝒟.Glued c → 𝒟'.Glued c'} {p : X.S} (hf : Intertwines (gluedJ (c := c) hk) (gluedJ (c := c') hk') f (𝒟.proj c p)) (hp : p ∈ 𝒟.dom c) {θ : X.S → Y.S}
    (hθ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) θ p) (he : ∀ᶠ q in 𝓝 p, θ q ∈ 𝒟'.dom c' ∧ 𝒟'.proj c' (θ q) = f (𝒟.proj c q)) : Intertwines k k' θ p := by
  have h1 : Intertwines k (gluedJ (c := c') hk') (fun q => 𝒟'.proj c' (θ q)) p := (hf.comp (intertwines_proj hk hp)).congr (he.mono fun q h => h.2)
  exact h1.cancel (intertwines_proj hk' he.self_of_nhds.1) (immersive_proj he.self_of_nhds.1) hθ

end Lift

end SFT
