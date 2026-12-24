import GWMemoir.General.TransitionNormalForm
import GWMemoir.General.GluedConvergence
import GWMemoir.General.GluedFamily
import GWMemoir.General.DiskStructureExists

/-!
# Isomorphisms between glued surfaces in the necks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17 and Appendix 5.1.
Let `g_w : S_{c(w)} → S'_{c'(w)}` be a core-smooth family of isomorphisms, and `x` a nodal point of `S` with
`c_x(w₀) = 0`, which `g_{w₀}` maps to the nodal point `y` of `S'`.  Then `g_w` maps the thin neck at `x` into the
neck at `y`, and in the coordinates `z` of the necks it is of the form `z ↦ z exp(A(w) + U(w, z, c_x(w)/z))` with smooth
`A`, `U`, by the Laurent splitting.

## Main results

* `annulusChart_mul`, `preconnected_subset_source`: the open necks of a glued surface.
* `CoreContinuousAt.neck_preimage`: the preimages of thin necks lie in thin necks.
* `exists_neck_image`: the image of a thin neck; `IsoFamilyAt.exists_neck_normalForm`: the normal form; `at_eq_zero_iff`.
* `contDiffAt_neckRead`: the smoothness of the family in the coordinates of the necks.
* **`exists_neck_factor`**: the formula `z ↦ z exp(A(w) + U(w, z, c_x(w)/z))`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric Function
open scoped ContDiff Manifold

noncomputable section

namespace GWMemoir.General

open SmallDiskStructure

variable {m n : ℕ}

/-! ## 1. The open necks -/

namespace SmallDiskStructure

variable {X : NodalSurface m} {𝒟 : SmallDiskStructure X} {c : PlumbingPar X} {x y : nodalPts X} {ζ : 𝒟.Glued c}

lemma mem_annulusChart_iff : ζ ∈ (𝒟.annulusChart c x).source ↔ ∃ p ∈ 𝒟.dom c, p ∈ 𝒟.disk x 1 ∧ 𝒟.proj c p = ζ := by
  rw [annulusChart_source]
  exact ⟨fun ⟨p, h1, h2⟩ => ⟨p, h1.1, h1.2, h2⟩, fun ⟨p, h1, h2, h3⟩ => ⟨p, ⟨h1, h2⟩, h3⟩⟩

lemma annulusChart_partner_source (h0 : c.at' x ≠ 0) :
    (𝒟.annulusChart c (partner x)).source = (𝒟.annulusChart c x).source := by
  have key : ∀ x : nodalPts X, c.at' x ≠ 0 →
      (𝒟.annulusChart c x).source ⊆ (𝒟.annulusChart c (partner x)).source := fun x h0 ζ h => by
    obtain ⟨p, h1, h2, rfl⟩ := mem_annulusChart_iff.1 h
    have hr := relAt_trans h0 h2 ((mem_dom_iff (disk_subset_cdisk _ _ h2)).1 h1 h0)
    exact mem_annulusChart_iff.2 ⟨_, hr.symm.mem_dom, hr.2.2.1, hr.proj_eq.symm⟩
  refine Subset.antisymm (fun ζ h => ?_) (key x h0)
  have := key (partner x) (by rwa [c.at_partner]) h
  rwa [partner_partner] at this

/-- The two coordinates of a point of a neck have the product `c_x`. -/
lemma annulusChart_mul (h0 : c.at' x ≠ 0) (h : ζ ∈ (𝒟.annulusChart c x).source) :
    𝒟.annulusChart c x ζ * 𝒟.annulusChart c (partner x) ζ = c.at' x := by
  obtain ⟨p, h1, h2, rfl⟩ := mem_annulusChart_iff.1 h
  have hr := relAt_trans h0 h2 ((mem_dom_iff (disk_subset_cdisk _ _ h2)).1 h1 h0)
  rw [annulusChart_proj h1 h2]
  conv_lhs => rw [hr.proj_eq]
  rw [annulusChart_proj hr.symm.mem_dom hr.2.2.1]; exact hr.2.2.2

lemma eq_or_of_mem_source (h : ζ ∈ (𝒟.annulusChart c x).source) (h' : ζ ∈ (𝒟.annulusChart c y).source) :
    (𝒟.annulusChart c y).source = (𝒟.annulusChart c x).source := by
  obtain ⟨p, h1, h2, h3⟩ := mem_annulusChart_iff.1 h
  obtain ⟨q, h1', h2', h3'⟩ := mem_annulusChart_iff.1 h'
  rcases (proj_eq_iff h1 h1').1 (h3.trans h3'.symm) with rfl | ⟨z, hz⟩
  · rw [eq_of_mem (disk_subset_cdisk _ _ h2) (disk_subset_cdisk _ _ h2')]
  · have e1 := eq_of_mem (disk_subset_cdisk _ _ h2) (disk_subset_cdisk _ _ hz.2.1)
    have e2 := eq_of_mem (disk_subset_cdisk _ _ h2') (disk_subset_cdisk _ _ hz.2.2.1)
    subst e1; rw [e2]; exact annulusChart_partner_source hz.1

/-- A connected set in the union of the open necks lies in one of them. -/
lemma preconnected_subset_source {A : Set (𝒟.Glued c)} (hA : IsPreconnected A)
    (h : ∀ ζ ∈ A, ∃ y, ζ ∈ (𝒟.annulusChart c y).source) (hζ : ζ ∈ A) (hx : ζ ∈ (𝒟.annulusChart c x).source) :
    A ⊆ (𝒟.annulusChart c x).source := by
  let V := ⋃ y : {y // Disjoint (𝒟.annulusChart c x).source (𝒟.annulusChart c y).source},
    (𝒟.annulusChart c y.1).source
  refine hA.subset_left_of_subset_union (v := V) (𝒟.annulusChart c x).open_source
    (isOpen_iUnion fun y => (𝒟.annulusChart c y.1).open_source) (disjoint_iUnion_right.2 fun y => y.2)
    (fun ξ hξ => ?_) ⟨ζ, hζ, hx⟩
  obtain ⟨y, hy⟩ := h ξ hξ
  by_cases hd : Disjoint (𝒟.annulusChart c x).source (𝒟.annulusChart c y).source
  · exact Or.inr (mem_iUnion.2 ⟨⟨y, hd⟩, hy⟩)
  · obtain ⟨η, h1, h2⟩ := not_disjoint_iff.1 hd
    exact Or.inl (eq_or_of_mem_source h1 h2 ▸ hy)

lemma neck_subset_source {ρ : ℝ} (hρ : ρ < 1) (h : ζ ∈ 𝒟.neck c x ρ) : ∃ y, ζ ∈ (𝒟.annulusChart c y).source := by
  obtain ⟨p, hp⟩ := lifts_nonempty ζ
  rcases h p hp with h1 | h1
  · exact ⟨x, mem_annulusChart_iff.2 ⟨p, hp.1, cdisk_subset_disk hρ h1, hp.2⟩⟩
  · exact ⟨partner x, mem_annulusChart_iff.2 ⟨p, hp.1, cdisk_subset_disk hρ h1, hp.2⟩⟩

end SmallDiskStructure

/-! ## 2. Preimages of thin necks -/

/-- A radius between `|c|` and `√|c|`. -/
def midR (c : ℂ) : ℝ := (‖c‖ + √‖c‖) / 2

lemma midR_spec {c : ℂ} (h0 : c ≠ 0) (h1 : ‖c‖ < 1) : ‖c‖ < midR c ∧ midR c < 1 ∧ midR c * midR c < ‖c‖ := by
  have hc := norm_pos_iff.2 h0
  have hs : 0 < √‖c‖ := Real.sqrt_pos.2 hc
  have h2 : √‖c‖ * √‖c‖ = ‖c‖ := Real.mul_self_sqrt hc.le
  have h3 : √‖c‖ < 1 := by nlinarith
  have h4 : ‖c‖ < √‖c‖ := by nlinarith
  refine ⟨by unfold midR; linarith, by unfold midR; linarith, ?_⟩
  have h5 : midR c < √‖c‖ := by unfold midR; linarith
  have h6 : 0 < midR c := by unfold midR; linarith
  nlinarith

section Preimage

variable {X : NodalSurface m} {Y : NodalSurface n} {𝒟 : SmallDiskStructure X} {𝒟' : SmallDiskStructure Y}
  {T : Type*} [TopologicalSpace T] {c : T → PlumbingPar X} {c' : T → PlumbingPar Y}
  {f : ∀ t, 𝒟.Glued (c t) → 𝒟'.Glued (c' t)} {t₀ : T}

/-- **The preimages of thin necks lie in thin necks.** -/
theorem CoreContinuousAt.neck_preimage (h : CoreContinuousAt 𝒟 𝒟' c c' f t₀) (hc : ContinuousAt c t₀) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) : ∃ ρ' > 0, ∀ᶠ t in 𝓝 t₀, ∀ y ζ, f t ζ ∈ 𝒟'.neck (c' t) y ρ' →
      ∃ x, (c t₀).at' x = 0 ∧ ζ ∈ 𝒟.neck (c t) x ρ := by
  classical
  -- the radii of the discs
  set r : nodalPts X → ℝ := fun x => if (c t₀).at' x = 0 then ρ else midR ((c t₀).at' x) with hr
  have hrp : ∀ x, r (partner x) = r x := fun x => by simp only [hr, (c t₀).at_partner]
  have hr1 : ∀ x, r x < 1 := fun x => by
    by_cases h0 : (c t₀).at' x = 0
    · simp only [hr, h0, if_true]; exact hρ1
    · simp only [hr, h0, if_false]; exact (midR_spec h0 ((c t₀).norm_lt x)).2.1
  set K : Set X.S := ⋂ x, (𝒟.disk x (r x))ᶜ with hK
  have hKc : IsCompact K := (isClosed_iInter fun x => (isOpen_disk x _).isClosed_compl).isCompact
  have hKn : ∀ p ∈ K, p ∈ 𝒟.dom (c t₀) ∧ p ∉ nodalPts X := fun p hp => by
    have hp' : ∀ x, p ∉ 𝒟.disk x (r x) := fun x => mem_iInter.1 hp x
    refine ⟨fun x h0 h1 => hp' x ?_, fun hn => hp' ⟨p, hn⟩ (self_mem_disk (𝒟 := 𝒟) ⟨p, hn⟩ ?_)⟩
    · refine cdisk_subset_disk ?_ h1
      simp only [hr, h0, if_false]; exact (midR_spec h0 ((c t₀).norm_lt x)).1
    · by_cases h0 : (c t₀).at' ⟨p, hn⟩ = 0
      · simp only [hr, h0, if_true]; exact hρ
      · simp only [hr, h0, if_false]
        exact (norm_nonneg _).trans_lt (midR_spec h0 ((c t₀).norm_lt _)).1
  -- the image of `K` stays away from the nodal points
  have h1 : ∀ p₀ ∈ K, ∀ᶠ z : (T × ℝ) × X.S in 𝓝 ((t₀, (0 : ℝ)), p₀),
      z.2 ∈ 𝒟.dom (c z.1.1) → ∀ y, f z.1.1 (𝒟.proj (c z.1.1) z.2) ∉ 𝒟'.neck (c' z.1.1) y z.1.2 := by
    intro p₀ hp₀
    obtain ⟨F, hF, hF0, hFe⟩ := h p₀ (hKn p₀ hp₀).1 (hKn p₀ hp₀).2
    have k1 : ContinuousAt (fun z : (T × ℝ) × X.S => (z.1.1, z.2)) ((t₀, (0 : ℝ)), p₀) := by fun_prop
    have k2 : ContinuousAt (fun z : (T × ℝ) × X.S => F (z.1.1, z.2)) ((t₀, (0 : ℝ)), p₀) :=
      ContinuousAt.comp (g := F) (f := fun z : (T × ℝ) × X.S => (z.1.1, z.2)) hF k1
    have k3 : ∀ y, ∀ᶠ z : (T × ℝ) × X.S in 𝓝 ((t₀, (0 : ℝ)), p₀), F (z.1.1, z.2) ∉ 𝒟'.cdisk y z.1.2 := by
      intro y
      by_cases hy : F (t₀, p₀) ∈ (𝒟'.chart y).source
      · have a1 : 𝒟'.chart y (F (t₀, p₀)) ≠ 0 := fun h0 => hF0 (by
          have := 𝒟'.chart_injOn y hy (𝒟'.mem y) (h0.trans (𝒟'.zero y).symm)
          rw [this]; exact y.2)
        have a2 : ContinuousAt (fun z : (T × ℝ) × X.S => ‖𝒟'.chart y (F (z.1.1, z.2))‖) ((t₀, (0 : ℝ)), p₀) :=
          (ContinuousAt.comp (g := 𝒟'.chart y) (f := fun z : (T × ℝ) × X.S => F (z.1.1, z.2))
            ((𝒟'.chart y).continuousAt hy) k2).norm
        have a3 : ContinuousAt (fun z : (T × ℝ) × X.S => z.1.2) ((t₀, (0 : ℝ)), p₀) := by fun_prop
        filter_upwards [a3.eventually_lt a2 (norm_pos_iff.2 a1)] with z hz h2 using not_le.2 hz h2.2
      · have a1 : F (t₀, p₀) ∉ 𝒟'.cdisk y 1 := fun h => hy h.1
        have a3 : ∀ᶠ z : (T × ℝ) × X.S in 𝓝 ((t₀, (0 : ℝ)), p₀), z.1.2 < 1 :=
          (by fun_prop : ContinuousAt (fun z : (T × ℝ) × X.S => z.1.2) ((t₀, (0 : ℝ)), p₀)).eventually
            (gt_mem_nhds zero_lt_one)
        filter_upwards [k2.preimage_mem_nhds ((isClosed_cdisk y le_rfl).isOpen_compl.mem_nhds a1), a3] with z hz h2 h3
        exact hz (cdisk_mono h2.le h3)
    filter_upwards [k1.eventually hFe, eventually_all.2 k3] with z a1 a2 hz y hy
    rcases hy (F (z.1.1, z.2)) ⟨a1.1, a1.2⟩ with h2 | h2
    · exact a2 _ h2
    · exact a2 _ h2
  have h2 := hKc.eventually_forall_of_forall_eventually (P := fun (a : T × ℝ) (p : X.S) =>
    p ∈ 𝒟.dom (c a.1) → ∀ y, f a.1 (𝒟.proj (c a.1) p) ∉ 𝒟'.neck (c' a.1) y a.2) h1
  rw [nhds_prod_eq, eventually_prod_iff] at h2
  obtain ⟨p1, h3, p2, h4, h5⟩ := h2
  obtain ⟨ρ', hρ', h6⟩ : ∃ ρ' > 0, p2 ρ' := by
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 h4
    exact ⟨ε / 2, by positivity, h (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)⟩
  -- the parameters near `t₀`
  have h7 : ∀ᶠ t in 𝓝 t₀, ∀ x, (c t₀).at' x ≠ 0 → r x * r x < ‖(c t).at' x‖ := by
    refine eventually_all.2 fun x => ?_
    by_cases h0 : (c t₀).at' x = 0
    · exact Eventually.of_forall fun t h => absurd h0 h
    · have := (continuousAt_at' hc x).norm.eventually (lt_mem_nhds (a := r x * r x) (by
        simp only [hr, h0, if_false]; exact (midR_spec h0 ((c t₀).norm_lt x)).2.2))
      filter_upwards [this] with t ht _ using ht
  refine ⟨ρ', hρ', ?_⟩
  filter_upwards [h3, h7] with t h8 h9 y ζ hζ
  have h10 : ∀ p ∈ 𝒟.lifts (c t) ζ, p ∉ K := fun p hp hpK => by
    have := h5 h8 h6 p hpK hp.1 y
    rw [show 𝒟.proj (c t) p = ζ from hp.2] at this; exact this hζ
  -- a lift outside the discs at the glued nodal pairs
  have h11 : ∃ p ∈ 𝒟.lifts (c t) ζ, ∀ x, (c t₀).at' x ≠ 0 → p ∉ 𝒟.disk x (r x) := by
    obtain ⟨p, hp⟩ := lifts_nonempty ζ
    by_cases h12 : ∀ x, (c t₀).at' x ≠ 0 → p ∉ 𝒟.disk x (r x)
    · exact ⟨p, hp, h12⟩
    · simp only [not_forall, not_not] at h12
      obtain ⟨x, h0, hx⟩ := h12
      have hx1 : p ∈ 𝒟.disk x 1 := disk_mono (hr1 x).le hx
      have hct : (c t).at' x ≠ 0 := fun h => by
        have := h9 x h0; rw [h, norm_zero] at this; nlinarith [mul_self_nonneg (r x)]
      have hrel := relAt_trans hct hx1 ((mem_dom_iff (disk_subset_cdisk _ _ hx1)).1 hp.1 hct)
      refine ⟨_, ⟨hrel.symm.mem_dom, hrel.proj_eq.symm.trans hp.2⟩, fun z hz hzd => ?_⟩
      have e1 := eq_of_mem (disk_subset_cdisk _ _ (disk_mono (hr1 z).le hzd)) (disk_subset_cdisk _ _ hrel.2.2.1)
      subst e1
      have a1 := hzd.2; have a2 := hx.2
      rw [hrp] at a1
      have a3 : ‖𝒟.chart x p‖ * ‖𝒟.chart (partner x) (𝒟.trans (c t) x p)‖ = ‖(c t).at' x‖ := by
        rw [← norm_mul, hrel.2.2.2]
      have a4 := h9 x h0
      rw [← a3] at a4
      exact absurd a4 (not_lt.2 (mul_le_mul a2.le a1.le (norm_nonneg _) ((norm_nonneg _).trans a2.le)))
  obtain ⟨p, hp, hpo⟩ := h11
  have key : ∀ q ∈ 𝒟.lifts (c t) ζ, (∀ x, (c t₀).at' x ≠ 0 → q ∉ 𝒟.disk x (r x)) →
      ∃ x, (c t₀).at' x = 0 ∧ q ∈ 𝒟.cdisk x ρ := fun q hq hqo => by
    have h13 := h10 q hq
    simp only [hK, mem_iInter, not_forall, mem_compl_iff, not_not] at h13
    obtain ⟨x, hx⟩ := h13
    have h0 : (c t₀).at' x = 0 := by by_contra h0; exact hqo x h0 hx
    refine ⟨x, h0, disk_subset_cdisk _ _ ?_⟩
    simpa only [hr, h0, if_true] using hx
  obtain ⟨x, h0, hx⟩ := key p hp hpo
  refine ⟨x, h0, fun q hq => ?_⟩
  have hp' := lifts_proj (𝒟 := 𝒟) hp.1
  rw [hp.2] at hp'
  rw [hp'] at hq
  rcases hq with rfl | ⟨z, hz⟩
  · exact Or.inl hx
  · have e1 := eq_of_mem (cdisk_mono hρ1.le hx) (disk_subset_cdisk _ _ hz.2.1)
    subst e1
    have hqd : q ∈ 𝒟.disk (partner x) 1 := hz.2.2.1
    obtain ⟨x', h0', hx'⟩ := key q ⟨hz.symm.mem_dom, hz.proj_eq.symm.trans hp.2⟩ fun z hz0 hzd => by
      have := eq_of_mem (disk_subset_cdisk _ _ (disk_mono (hr1 z).le hzd)) (disk_subset_cdisk _ _ hqd)
      subst this; rw [(c t₀).at_partner] at hz0; exact hz0 h0
    have := eq_of_mem (cdisk_mono hρ1.le hx') (disk_subset_cdisk _ _ hqd)
    subst this; exact Or.inr hx'

end Preimage

/-! ## 3. Families of isomorphisms, and the images of thin necks -/

section Image

variable {X Y : NodalSurface m} {𝒟 : SmallDiskStructure X} {𝒟' : SmallDiskStructure Y}
  {T : Type*} [TopologicalSpace T]

/-- A core-continuous family `g_t` of isomorphisms between glued surfaces near `t₀`, with the inverse family `f_t`. -/
structure IsoFamilyAt (𝒟 : SmallDiskStructure X) (𝒟' : SmallDiskStructure Y) (c : T → PlumbingPar X)
    (c' : T → PlumbingPar Y) (g : ∀ t, 𝒟.Glued (c t) → 𝒟'.Glued (c' t)) (f : ∀ t, 𝒟'.Glued (c' t) → 𝒟.Glued (c t))
    (t₀ : T) : Prop where
  cont : ContinuousAt c t₀
  cont' : ContinuousAt c' t₀
  core : CoreContinuousAt 𝒟 𝒟' c c' g t₀
  core' : CoreContinuousAt 𝒟' 𝒟 c' c f t₀
  iso : ∀ᶠ t in 𝓝 t₀, ∃ (k : AlmostComplexStructure E2 X.S) (hk : 𝒟.AgreesOn k)
    (k' : AlmostComplexStructure E2 Y.S) (hk' : 𝒟'.AgreesOn k')
    (φ : (𝒟.glueC (c t) k hk).Iso (𝒟'.glueC (c' t) k' hk')), ∀ ζ, φ.φ ζ = g t ζ
  inv : ∀ᶠ t in 𝓝 t₀, ∀ ζ, f t (g t ζ) = ζ

variable {c : T → PlumbingPar X} {c' : T → PlumbingPar Y} {g : ∀ t, 𝒟.Glued (c t) → 𝒟'.Glued (c' t)}
  {f : ∀ t, 𝒟'.Glued (c' t) → 𝒟.Glued (c t)} {t₀ : T}

namespace IsoFamilyAt

lemma symm (h : IsoFamilyAt 𝒟 𝒟' c c' g f t₀) : IsoFamilyAt 𝒟' 𝒟 c' c f g t₀ := by
  have key : ∀ᶠ t in 𝓝 t₀, ∃ (k : AlmostComplexStructure E2 X.S) (hk : 𝒟.AgreesOn k)
      (k' : AlmostComplexStructure E2 Y.S) (hk' : 𝒟'.AgreesOn k')
      (φ : (𝒟.glueC (c t) k hk).Iso (𝒟'.glueC (c' t) k' hk')), (∀ ζ, φ.φ ζ = g t ζ) ∧ ∀ ζ, φ.symm.φ ζ = f t ζ := by
    filter_upwards [h.iso, h.inv] with t ⟨k, hk, k', hk', φ, hφ⟩ hi
    refine ⟨k, hk, k', hk', φ, hφ, fun ζ => ?_⟩
    have := hi (φ.symm.φ ζ)
    rw [← hφ, NodalSurface.Iso.apply_symm_apply] at this; exact this.symm
  refine ⟨h.cont', h.cont, h.core', h.core, ?_, ?_⟩
  · filter_upwards [key] with t ⟨k, hk, k', hk', φ, h1, h2⟩ using ⟨k', hk', k, hk, φ.symm, h2⟩
  · filter_upwards [key] with t ⟨k, hk, k', hk', φ, h1, h2⟩ ζ
    rw [← h1, ← h2, NodalSurface.Iso.apply_symm_apply]

/-- An unglued nodal pair is mapped to an unglued nodal pair. -/
lemma exists_node_image (h : IsoFamilyAt 𝒟 𝒟' c c' g f t₀) {x : nodalPts X} (h0 : (c t₀).at' x = 0) :
    ∃ y : nodalPts Y, (c' t₀).at' y = 0 ∧ g t₀ (𝒟.proj (c t₀) x.1) = 𝒟'.proj (c' t₀) y.1 ∧
      g t₀ (𝒟.proj (c t₀) (partner x).1) = 𝒟'.proj (c' t₀) (partner y).1 := by
  obtain ⟨k, hk, k', hk', φ, hφ⟩ := h.iso.self_of_nhds
  have h1 : s(𝒟.proj (c t₀) x.1, 𝒟.proj (c t₀) (partner x).1) ∈ (𝒟.glueC (c t₀) k hk).nodes := ⟨x, h0, rfl⟩
  obtain ⟨y, hy, h2⟩ : s(φ.φ (𝒟.proj (c t₀) x.1), φ.φ (𝒟.proj (c t₀) (partner x).1)) ∈
    𝒟'.gluedNodes (c' t₀) := iso_mem_nodes φ h1
  rw [hφ, hφ] at h2
  rcases Sym2.eq_iff.1 h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact ⟨y, hy, h3, h4⟩
  · exact ⟨partner y, by rwa [(c' t₀).at_partner], h3, by rwa [partner_partner]⟩

end IsoFamilyAt

private lemma mem_neck_pt {c : PlumbingPar X} {x : nodalPts X} {z : ℂ} {ρ : ℝ} (hρ1 : ρ < 1)
    (hz : ‖z‖ < ρ) (hz' : c.at' x ≠ 0 → ‖c.at' x‖ / ρ < ‖z‖) :
    𝒟.pt x z ∈ 𝒟.dom c ∧ 𝒟.proj c (𝒟.pt x z) ∈ 𝒟.neck c x ρ := by
  have hρ0 : 0 < ρ := (norm_nonneg _).trans_lt hz
  have hz1 : ‖z‖ < 1 := hz.trans hρ1
  have hlt : c.at' x ≠ 0 → ‖c.at' x‖ < ‖z‖ := fun h0 => lt_of_le_of_lt (by
    rw [le_div_iff₀ hρ0]; exact mul_le_of_le_one_right (norm_nonneg _) hρ1.le) (hz' h0)
  have hd : 𝒟.pt x z ∈ 𝒟.dom c := (mem_dom_iff (pt_mem_cdisk hz1.le hz1.le)).2 fun h0 => by
    rw [chart_pt hz1.le]; exact hlt h0
  refine ⟨hd, fun q hq => ?_⟩
  rw [lifts_proj hd] at hq
  rcases hq with rfl | ⟨y, hr⟩
  · exact Or.inl (pt_mem_cdisk hz1.le hz.le)
  · have hy : x = y := eq_of_mem (pt_mem_cdisk hz1.le hz1.le) (disk_subset_cdisk _ _ hr.2.1)
    subst hy
    refine Or.inr ⟨hr.2.2.1.1, ?_⟩
    have h1 := hr.2.2.2
    rw [chart_pt hz1.le] at h1
    have h2 : ‖z‖ * ‖𝒟.chart (partner x) q‖ = ‖c.at' x‖ := by rw [← norm_mul, h1]
    have h3 := hz' hr.1
    rw [div_lt_iff₀ hρ0, ← h2] at h3
    exact (lt_of_mul_lt_mul_left h3 (norm_nonneg _)).le

/-- **The image of a thin neck**: `g_t` maps the points with the coordinate `z`, `|c_x(t)|/ρ < |z| < ρ`, into the open
neck at `y`. -/
theorem IsoFamilyAt.exists_neck_image (h : IsoFamilyAt 𝒟 𝒟' c c' g f t₀) {x : nodalPts X} {y : nodalPts Y}
    (h0 : (c t₀).at' x = 0) (hy : g t₀ (𝒟.proj (c t₀) x.1) ∈ (𝒟'.annulusChart (c' t₀) y).source) :
    ∃ ρ₀ > 0, ∀ ρ > 0, ρ ≤ ρ₀ → ρ < 1 ∧ ∀ᶠ t in 𝓝 t₀, ∀ z : ℂ, ‖z‖ < ρ →
      ((c t).at' x ≠ 0 → ‖(c t).at' x‖ / ρ < ‖z‖) →
      𝒟.pt x z ∈ 𝒟.dom (c t) ∧ g t (𝒟.proj (c t) (𝒟.pt x z)) ∈ (𝒟'.annulusChart (c' t) y).source := by
  obtain ⟨ρ', hρ', hN⟩ := h.core'.neck_preimage h.cont' (ρ := 1 / 2) (by norm_num) (by norm_num)
  -- at `t₀`
  obtain ⟨ρ₁, hρ₁, hρ₁1, h1⟩ : ∃ ρ₁ > 0, ρ₁ < 1 ∧ ∀ z : ℂ, ‖z‖ < ρ₁ →
      g t₀ (𝒟.proj (c t₀) (𝒟.pt x z)) ∈ (𝒟'.annulusChart (c' t₀) y).source := by
    obtain ⟨k, hk, k', hk', φ, hφ⟩ := h.iso.self_of_nhds
    have hd : 𝒟.pt x 0 ∈ 𝒟.dom (c t₀) := by rw [pt_zero]; exact (nodal_mem_dom_iff x).2 h0
    have a1 : ContinuousAt (fun z : ℂ => φ.φ (𝒟.proj (c t₀) (𝒟.pt x z))) 0 :=
      φ.φ.continuous.continuousAt.comp (ContinuousAt.comp (g := 𝒟.proj (c t₀))
        (GluingRel.mdifferentiableAt_proj (G := 𝒟.plumb (c t₀)) hd).continuousAt
        (contMDiffAt_pt (by simp)).continuousAt)
    have a2 : φ.φ (𝒟.proj (c t₀) (𝒟.pt x 0)) ∈ (𝒟'.annulusChart (c' t₀) y).source := by
      rw [pt_zero, hφ]; exact hy
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1
      (a1.preimage_mem_nhds ((𝒟'.annulusChart (c' t₀) y).open_source.mem_nhds a2))
    refine ⟨min ε (1 / 2), by positivity, (min_le_right _ _).trans_lt (by norm_num), fun z hz => ?_⟩
    have := h2 (y := z) (by rw [dist_zero_right]; exact hz.trans_le (min_le_left _ _))
    rw [← hφ]; exact this
  refine ⟨min ρ' ρ₁, by positivity, fun ρ hρ hle => ?_⟩
  have hρ1 : ρ < 1 := (hle.trans (min_le_right _ _)).trans_lt hρ₁1
  refine ⟨hρ1, ?_⟩
  -- a point of the neck
  set z₀ : ℂ := ((ρ / 2 : ℝ) : ℂ) with hz₀
  have hz₀n : ‖z₀‖ = ρ / 2 := by rw [hz₀, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hz₀1 : ‖z₀‖ < 1 := by rw [hz₀n]; linarith
  have hd₀ := (mem_neck_pt (𝒟 := 𝒟) (c := c t₀) (x := x) hρ1 (z := z₀) (by rw [hz₀n]; linarith) fun h => absurd h0 h).1
  have hn₀ : 𝒟.pt x z₀ ∉ nodalPts X := fun hn => by
    have e := eq_of_nodal_mem (𝒟 := 𝒟) (y := ⟨_, hn⟩) (x := x) (pt_mem_cdisk hz₀1.le hz₀1.le)
    have e2 : 𝒟.chart x (𝒟.pt x z₀) = 𝒟.chart x x.1 := congrArg (fun u => 𝒟.chart x u.1) e
    rw [𝒟.zero, chart_pt hz₀1.le] at e2
    rw [e2, norm_zero] at hz₀n; linarith
  obtain ⟨q₀, hq1, hq2, hq3⟩ := mem_annulusChart_iff.1 (h1 z₀ (by
    rw [hz₀n]; have := hle.trans (min_le_right _ _); linarith))
  obtain ⟨F, hF, hF0, hFe⟩ := h.core.exists_lift h.cont' hd₀ hn₀ hq1 hq3
  have k1 : ContinuousAt (fun t => (t, 𝒟.pt x z₀)) t₀ := continuousAt_id.prodMk continuousAt_const
  have k2 : ContinuousAt (fun t => F (t, 𝒟.pt x z₀)) t₀ := ContinuousAt.comp (g := F) hF k1
  have k3 : ∀ᶠ t in 𝓝 t₀, F (t, 𝒟.pt x z₀) ∈ 𝒟'.disk y 1 :=
    k2.preimage_mem_nhds ((isOpen_disk y 1).mem_nhds (by rw [hF0]; exact hq2))
  have k4 : ∀ᶠ t in 𝓝 t₀, ‖(c t).at' x‖ < ρ * (ρ / 2) :=
    (continuousAt_at' h.cont x).norm.eventually (gt_mem_nhds (by simp only [h0, norm_zero]; positivity))
  filter_upwards [hN, k1.eventually hFe, k3, k4, h.iso, h.inv] with t a1 a2 a3 a4 a5 a6
  obtain ⟨k, hk, k', hk', φ, hφ⟩ := a5
  set Z : Set ℂ := {z | ‖z‖ < ρ ∧ ((c t).at' x ≠ 0 → ‖(c t).at' x‖ / ρ < ‖z‖)} with hZ
  have hZn : ∀ z ∈ Z, 𝒟.pt x z ∈ 𝒟.dom (c t) ∧ 𝒟.proj (c t) (𝒟.pt x z) ∈ 𝒟.neck (c t) x ρ :=
    fun z hz => mem_neck_pt hρ1 hz.1 hz.2
  have hz₀Z : z₀ ∈ Z := ⟨by rw [hz₀n]; linarith, fun _ => by rw [hz₀n, div_lt_iff₀ hρ]; linarith⟩
  have hZc : IsPreconnected Z := by
    by_cases hc0 : (c t).at' x = 0
    · have : Z = ball 0 ρ := by ext z; simp [hZ, hc0]
      rw [this]; exact (convex_ball _ _).isPreconnected
    · have : Z = ann (‖(c t).at' x‖ / ρ) ρ := by
        ext z; simp only [hZ, ann, mem_ofPred_eq, hc0, ne_eq, not_false_eq_true, true_implies]; exact and_comm
      rw [this]
      exact isPreconnected_ann (div_pos (norm_pos_iff.2 hc0) hρ) (by rw [div_lt_iff₀ hρ]; nlinarith)
  have hcont : ContinuousOn (fun z => φ.φ (𝒟.proj (c t) (𝒟.pt x z))) Z := fun z hz =>
    (φ.φ.continuous.continuousAt.comp (ContinuousAt.comp (g := 𝒟.proj (c t))
      (GluingRel.mdifferentiableAt_proj (G := 𝒟.plumb (c t)) (hZn z hz).1).continuousAt
      (contMDiffAt_pt (hz.1.trans hρ1).le).continuousAt)).continuousWithinAt
  have hsub := preconnected_subset_source (𝒟 := 𝒟') (c := c' t) (x := y) (hZc.image _ hcont) (fun ζ hζ => by
    obtain ⟨z, hz, rfl⟩ := hζ
    simp only [hφ]
    obtain ⟨y', -, hy'⟩ := a1 x (g t (𝒟.proj (c t) (𝒟.pt x z))) (by
      rw [a6]; exact neck_mono x (hle.trans (min_le_left _ _)) (hZn z hz).2)
    exact neck_subset_source (by norm_num) hy') ⟨z₀, hz₀Z, rfl⟩ (by
      simp only [hφ]
      exact mem_annulusChart_iff.2 ⟨_, a2.1, a3, a2.2⟩)
  intro z hz hz'
  exact ⟨(hZn z ⟨hz, hz'⟩).1, by rw [← hφ]; exact hsub ⟨z, ⟨hz, hz'⟩, rfl⟩⟩

/-- `c_x(t) = 0` iff `c'_y(t) = 0`. -/
theorem IsoFamilyAt.at_eq_zero_iff (h : IsoFamilyAt 𝒟 𝒟' c c' g f t₀) {x : nodalPts X} {y : nodalPts Y}
    (h0 : (c t₀).at' x = 0) (h0' : (c' t₀).at' y = 0) (hxy : g t₀ (𝒟.proj (c t₀) x.1) = 𝒟'.proj (c' t₀) y.1) :
    ∀ᶠ t in 𝓝 t₀, (c t).at' x = 0 ↔ (c' t).at' y = 0 := by
  have key : ∀ {X Y : NodalSurface m} {𝒟 : SmallDiskStructure X} {𝒟' : SmallDiskStructure Y}
      {c : T → PlumbingPar X} {c' : T → PlumbingPar Y} {g : ∀ t, 𝒟.Glued (c t) → 𝒟'.Glued (c' t)}
      {f : ∀ t, 𝒟'.Glued (c' t) → 𝒟.Glued (c t)} (h : IsoFamilyAt 𝒟 𝒟' c c' g f t₀) {x : nodalPts X}
      {y : nodalPts Y} (h0 : (c t₀).at' x = 0) (h0' : (c' t₀).at' y = 0)
      (hxy : g t₀ (𝒟.proj (c t₀) x.1) = 𝒟'.proj (c' t₀) y.1),
      ∀ᶠ t in 𝓝 t₀, (c t).at' x = 0 → (c' t).at' y = 0 := by
    intro X Y 𝒟 𝒟' c c' g f h x y h0 h0' hxy
    obtain ⟨ρ, hρ, h1⟩ := h.exists_neck_image h0 (y := y) (by
      rw [hxy]
      exact mem_annulusChart_iff.2 ⟨_, (nodal_mem_dom_iff y).2 h0', self_mem_disk y one_pos, rfl⟩)
    filter_upwards [(h1 ρ hρ le_rfl).2, h.iso] with t a1 ⟨k, hk, k', hk', φ, hφ⟩ hx
    have a2 := (a1 0 (by simpa using hρ) fun h => absurd hx h).2
    rw [pt_zero] at a2
    have a3 : g t (𝒟.proj (c t) x.1) ∈ nodalPts (𝒟'.glueC (c' t) k' hk') := by
      have := (nodalMap φ ⟨_, (mem_nodalPts_glueC hk).2 ⟨x, hx, rfl⟩⟩).2
      rwa [nodalMap_coe, hφ] at this
    obtain ⟨y', hy', hy2⟩ := (mem_nodalPts_glueC hk').1 a3
    obtain ⟨p, hp1, hp2, hp3⟩ := mem_annulusChart_iff.1 a2
    have a4 : y'.1 = p := (proj_nodal_eq_iff hy' hp1).1 (hy2.trans hp3.symm)
    rw [← a4] at hp2
    rwa [← eq_of_nodal_mem (disk_subset_cdisk _ _ hp2)]
  have hyx : f t₀ (𝒟'.proj (c' t₀) y.1) = 𝒟.proj (c t₀) x.1 := by rw [← hxy]; exact h.inv.self_of_nhds _
  filter_upwards [key h h0 h0' hxy, key h.symm h0' h0 hyx] with t a1 a2 using ⟨a1, a2⟩

end Image

/-! ## 4. The reading in the coordinates of the necks -/

section Read

variable {X Y : NodalSurface m} {𝒟 : SmallDiskStructure X} {𝒟' : SmallDiskStructure Y}
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {c : P → PlumbingPar X} {c' : P → PlumbingPar Y} {g : ∀ t, 𝒟.Glued (c t) → 𝒟'.Glued (c' t)}
  {f : ∀ t, 𝒟'.Glued (c' t) → 𝒟.Glued (c t)} {w₀ : P}

variable (𝒟 𝒟' c c' g) in
/-- The family `g_w` in the coordinates `z` of the necks at `x` and `y`. -/
def neckRead (x : nodalPts X) (y : nodalPts Y) (p : P × ℂ) : ℂ :=
  𝒟'.annulusChart (c' p.1) y (g p.1 (𝒟.proj (c p.1) (𝒟.pt x p.2)))

/-- **The smoothness of the reading** in the coordinates of the necks. -/
theorem contDiffAt_neckRead {w : P} (hg : CoreSmoothAt 𝒟 𝒟' id c c' g w) (hc' : SmoothPar id c' w)
    {x : nodalPts X} {y : nodalPts Y} {z : ℂ} (hz0 : z ≠ 0) (hz1 : ‖z‖ < 1) (hd : 𝒟.pt x z ∈ 𝒟.dom (c w))
    (hy : g w (𝒟.proj (c w) (𝒟.pt x z)) ∈ (𝒟'.annulusChart (c' w) y).source) :
    ContDiffAt ℝ ∞ (neckRead 𝒟 𝒟' c c' g x y) (w, z) := by
  have hn₀ : 𝒟.pt x z ∉ nodalPts X := fun hn => by
    have e := eq_of_nodal_mem (𝒟 := 𝒟) (y := ⟨_, hn⟩) (x := x) (pt_mem_cdisk hz1.le hz1.le)
    have e2 : 𝒟.chart x (𝒟.pt x z) = 𝒟.chart x x.1 := congrArg (fun u => 𝒟.chart x u.1) e
    rw [𝒟.zero, chart_pt hz1.le] at e2
    exact hz0 e2
  obtain ⟨q₀, hq1, hq2, hq3⟩ := mem_annulusChart_iff.1 hy
  obtain ⟨F, hF, hF0, hFe⟩ := hg.exists_lift continuousAt_id hc' hd hn₀ hq1 hq3
  have hin : ContMDiffAt 𝓘(ℝ, P × ℂ) (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) ∞ (fun p : P × ℂ => (p.1, 𝒟.pt x p.2)) (w, z) :=
    (contDiffAt_fst.contMDiffAt).prodMk (ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) (w, z) (g := 𝒟.pt x)
      (contMDiffAt_pt hz1.le) contDiffAt_snd.contMDiffAt)
  have hFin : ContMDiffAt 𝓘(ℝ, P × ℂ) 𝓘(ℝ, E2) ∞ (fun p : P × ℂ => F (p.1, 𝒟.pt x p.2)) (w, z) :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, P).prod 𝓘(ℝ, E2)) (w, z) hF hin
  have hq2' : F (w, 𝒟.pt x z) ∈ 𝒟'.disk y 1 := by
    have : F (w, 𝒟.pt x z) = q₀ := hF0
    rw [this]; exact hq2
  have hP : ContMDiffAt 𝓘(ℝ, P × ℂ) 𝓘(ℝ, ℂ) ∞ (fun p : P × ℂ => 𝒟'.chart y (F (p.1, 𝒟.pt x p.2))) (w, z) :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (w, z) (g := 𝒟'.chart y) (contMDiffAt_chart hq2'.1) hFin
  refine (contMDiffAt_iff_contDiffAt.1 hP).congr_of_eventuallyEq ?_
  filter_upwards [hFin.continuousAt.preimage_mem_nhds ((isOpen_disk y 1).mem_nhds hq2'),
    hin.continuousAt.eventually hFe] with p a1 a2
  rw [neckRead, ← a2.2]
  exact annulusChart_proj a2.1 a1

private lemma smooth_of_holo {h : ℂ → ℂ} {O : Set ℂ} (hO : IsOpen O) (hh : DifferentiableOn ℂ h O) {z : ℂ}
    (hz : z ∈ O) : ContDiffAt ℝ ∞ h z := ((hh.contDiffOn hO).contDiffAt (hO.mem_nhds hz)).restrict_scalars ℝ

/-- The reading at an unglued nodal pair is a holomorphic coordinate change. -/
theorem neckRead_unglued {w : P} (hiso : ∃ (k : AlmostComplexStructure E2 X.S) (hk : 𝒟.AgreesOn k)
    (k' : AlmostComplexStructure E2 Y.S) (hk' : 𝒟'.AgreesOn k')
    (φ : (𝒟.glueC (c w) k hk).Iso (𝒟'.glueC (c' w) k' hk')), ∀ ζ, φ.φ ζ = g w ζ) {x : nodalPts X} {y : nodalPts Y}
    (_h0 : (c w).at' x = 0) (h0' : (c' w).at' y = 0) (hxy : g w (𝒟.proj (c w) x.1) = 𝒟'.proj (c' w) y.1)
    {r : ℝ} (hr1 : r < 1) (hr : 0 < r) (h3 : ∀ z : ℂ, ‖z‖ < r → 𝒟.pt x z ∈ 𝒟.dom (c w) ∧
      g w (𝒟.proj (c w) (𝒟.pt x z)) ∈ (𝒟'.annulusChart (c' w) y).source) :
    neckRead 𝒟 𝒟' c c' g x y (w, 0) = 0 ∧
    DifferentiableOn ℂ (fun z => neckRead 𝒟 𝒟' c c' g x y (w, z)) (ball 0 r) ∧
      (∀ z ∈ ball (0 : ℂ) r, z ≠ 0 → neckRead 𝒟 𝒟' c c' g x y (w, z) ≠ 0) ∧
        deriv (fun z => neckRead 𝒟 𝒟' c c' g x y (w, z)) 0 ≠ 0 := by
  set F₀ : ℂ → ℂ := fun z => neckRead 𝒟 𝒟' c c' g x y (w, z) with hF₀
  have hF00 : F₀ 0 = 0 := by
    simp only [hF₀, neckRead]
    rw [pt_zero, hxy, annulusChart_proj ((nodal_mem_dom_iff y).2 h0') (self_mem_disk y one_pos), 𝒟'.zero]
  refine ⟨hF00, ?_⟩
  obtain ⟨k, hk, k', hk', φ, hφ⟩ := hiso
  have hφ' : ∀ ζ, φ.φ ζ = g w ζ := hφ
  have a1 : ∀ z ∈ ball (0 : ℂ) r, z ∈ (𝒟.annulusChart (c w) x).target ∧
      (𝒟.annulusChart (c w) x).symm z = 𝒟.proj (c w) (𝒟.pt x z) := fun z hz => by
    have hz' := mem_ball_zero_iff.1 hz
    have hz1 := hz'.trans hr1
    have b1 : 𝒟.proj (c w) (𝒟.pt x z) ∈ (𝒟.annulusChart (c w) x).source :=
      mem_annulusChart_iff.2 ⟨_, (h3 z hz').1, pt_mem_disk hz1.le hz1, rfl⟩
    have b2 : 𝒟.annulusChart (c w) x (𝒟.proj (c w) (𝒟.pt x z)) = z := by
      rw [annulusChart_proj (h3 z hz').1 (pt_mem_disk hz1.le hz1), chart_pt hz1.le]
    have b3 := (𝒟.annulusChart (c w) x).map_source b1
    have b4 := (𝒟.annulusChart (c w) x).left_inv b1
    rw [b2] at b3 b4
    exact ⟨b3, b4⟩
  have a2 : ∀ z ∈ ball (0 : ℂ) r, F₀ z = 𝒟'.annulusChart (c' w) y (φ.φ ((𝒟.annulusChart (c w) x).symm z)) :=
    fun z hz => by rw [(a1 z hz).2, hφ']; rfl
  have a3 : ∀ z ∈ ball (0 : ℂ) r, φ.φ ((𝒟.annulusChart (c w) x).symm z) ∈ (𝒟'.annulusChart (c' w) y).source :=
    fun z hz => by rw [(a1 z hz).2, hφ']; exact (h3 z (mem_ball_zero_iff.1 hz)).2
  have a4 : ∀ z ∈ ball (0 : ℂ) r, DifferentiableAt ℂ F₀ z := fun z hz =>
    (transition_differentiableAt (annulusChart_hol hk) (annulusChart_hol hk') φ (a1 z hz).1 (a3 z hz)).congr_of_eventuallyEq
      (by filter_upwards [isOpen_ball.mem_nhds hz] with y hy using a2 y hy)
  have hm0 : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr
  -- the inverse
  set G : ℂ → ℂ := fun v => 𝒟.annulusChart (c w) x (φ.symm.φ ((𝒟'.annulusChart (c' w) y).symm v)) with hG
  have a5 : ∀ z ∈ ball (0 : ℂ) r, G (F₀ z) = z := fun z hz => by
    simp only [hG]
    rw [a2 z hz, (𝒟'.annulusChart (c' w) y).left_inv (a3 z hz), NodalSurface.Iso.symm_apply_apply,
      (𝒟.annulusChart (c w) x).right_inv (a1 z hz).1]
  have a6 : DifferentiableAt ℂ G (F₀ 0) := by
    refine transition_differentiableAt (annulusChart_hol hk') (annulusChart_hol hk) φ.symm ?_ ?_
    · rw [a2 0 hm0]; exact (𝒟'.annulusChart (c' w) y).map_source (a3 0 hm0)
    · rw [a2 0 hm0, (𝒟'.annulusChart (c' w) y).left_inv (a3 0 hm0), NodalSurface.Iso.symm_apply_apply]
      exact (𝒟.annulusChart (c w) x).map_target (a1 0 hm0).1
  refine ⟨fun z hz => (a4 z hz).differentiableWithinAt, fun z hz hz0 hF => hz0 ?_, fun hd => ?_⟩
  · have hF' : F₀ z = 0 := hF
    have := a5 z hz; rw [hF', ← hF00, a5 0 hm0] at this; exact this.symm
  · have b1 := a6.hasDerivAt.comp (0 : ℂ) (a4 0 hm0).hasDerivAt
    have b2 : (G ∘ F₀) =ᶠ[𝓝 0] id := by
      filter_upwards [isOpen_ball.mem_nhds hm0] with y hy using a5 y hy
    have b3 := (b1.congr_of_eventuallyEq b2.symm).unique (hasDerivAt_id (0 : ℂ))
    rw [hd, mul_zero] at b3; exact zero_ne_one b3

/-- **The logarithm of the reading near the boundary circle** of a neck. -/
theorem IsoFamilyAt.exists_log_read (h : IsoFamilyAt 𝒟 𝒟' c c' g f w₀)
    (hs : ∀ᶠ w in 𝓝 w₀, CoreSmoothAt 𝒟 𝒟' id c c' g w ∧ SmoothPar id c' w) {x : nodalPts X} {y : nodalPts Y}
    (h0 : (c w₀).at' x = 0) (h0' : (c' w₀).at' y = 0)
    (hxy : g w₀ (𝒟.proj (c w₀) x.1) = 𝒟'.proj (c' w₀) y.1) :
    ∃ r > 0, ∀ ρ₀ ρ₁ : ℝ, 0 < ρ₀ → ρ₁ < r → ∃ L : P × ℂ → ℂ, ∀ᶠ w in 𝓝 w₀, ∀ z ∈ ann ρ₀ ρ₁,
      ContDiffAt ℝ ∞ L (w, z) ∧ Complex.exp (L (w, z)) = neckRead 𝒟 𝒟' c c' g x y (w, z) / z := by
  have hsrc : g w₀ (𝒟.proj (c w₀) x.1) ∈ (𝒟'.annulusChart (c' w₀) y).source := by
    rw [hxy]; exact mem_annulusChart_iff.2 ⟨_, (nodal_mem_dom_iff y).2 h0', self_mem_disk y one_pos, rfl⟩
  obtain ⟨r, hr, h1⟩ := h.exists_neck_image h0 hsrc
  obtain ⟨hr1, h2⟩ := h1 r hr le_rfl
  refine ⟨r, hr, fun ρ₀ ρ₁ hρ₀ hρ₁ => ?_⟩
  -- the map at `w₀`
  set F₀ : ℂ → ℂ := fun z => neckRead 𝒟 𝒟' c c' g x y (w₀, z) with hF₀
  have h3 : ∀ z : ℂ, ‖z‖ < r → 𝒟.pt x z ∈ 𝒟.dom (c w₀) ∧
      g w₀ (𝒟.proj (c w₀) (𝒟.pt x z)) ∈ (𝒟'.annulusChart (c' w₀) y).source := fun z hz =>
    h2.self_of_nhds z hz fun h => absurd h0 h
  obtain ⟨hF00', hF₀d⟩ := neckRead_unglued h.iso.self_of_nhds h0 h0' hxy hr1 hr h3
  have hF00 : F₀ 0 = 0 := hF00'
  obtain ⟨hF₀1, hF₀2, hF₀3⟩ := hF₀d
  have hq : DifferentiableOn ℂ (dslope F₀ 0) (ball 0 r) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self hr))).2 hF₀1
  have hq1 : ∀ z : ℂ, z ≠ 0 → dslope F₀ 0 z = F₀ z / z := fun z hz => by
    rw [dslope_of_ne _ hz, slope_def_field, hF00, sub_zero, sub_zero]
  obtain ⟨l₀, hl₀, hl₀e⟩ := exists_log_ball hr hq fun z hz => by
    by_cases hz0 : z = 0
    · rw [hz0, dslope_same]; exact hF₀3
    · rw [hq1 z hz0]; exact div_ne_zero (hF₀2 z hz hz0) hz0
  refine ⟨fun p => l₀ p.2 + Complex.log (neckRead 𝒟 𝒟' c c' g x y p / F₀ p.2), ?_⟩
  have hc : ∀ᶠ w in 𝓝 w₀, ‖(c w).at' x‖ < r * ρ₀ :=
    (continuousAt_at' h.cont x).norm.eventually (gt_mem_nhds (by simp only [h0, norm_zero]; positivity))
  -- the smoothness of the reading
  have h4 : ∀ᶠ w in 𝓝 w₀, ∀ z ∈ closedBall (0 : ℂ) ρ₁ \ ball 0 ρ₀,
      ContDiffAt ℝ ∞ (neckRead 𝒟 𝒟' c c' g x y) (w, z) := by
    filter_upwards [h2, hs, hc] with w a1 a2 a3 z hz
    have b1 : ‖z‖ < r := (mem_closedBall_zero_iff.1 hz.1).trans_lt hρ₁
    have b2 : ρ₀ ≤ ‖z‖ := not_lt.1 fun h => hz.2 (mem_ball_zero_iff.2 h)
    obtain ⟨b3, b4⟩ := a1 z b1 fun _ => lt_of_lt_of_le (by rw [div_lt_iff₀ hr]; linarith) b2
    exact contDiffAt_neckRead a2.1 a2.2 (norm_pos_iff.1 (hρ₀.trans_le b2)) (b1.trans hr1) b3 b4
  have hF₀ne : ∀ z ∈ closedBall (0 : ℂ) ρ₁ \ ball 0 ρ₀, z ∈ ball (0 : ℂ) r ∧ z ≠ 0 ∧ F₀ z ≠ 0 := fun z hz => by
    have b1 : ‖z‖ < r := (mem_closedBall_zero_iff.1 hz.1).trans_lt hρ₁
    have b2 : ρ₀ ≤ ‖z‖ := not_lt.1 fun h => hz.2 (mem_ball_zero_iff.2 h)
    have b3 : z ≠ 0 := norm_pos_iff.1 (hρ₀.trans_le b2)
    exact ⟨mem_ball_zero_iff.2 b1, b3, hF₀2 z (mem_ball_zero_iff.2 b1) b3⟩
  have h5 : ∀ᶠ w in 𝓝 w₀, ∀ z ∈ closedBall (0 : ℂ) ρ₁ \ ball 0 ρ₀,
      neckRead 𝒟 𝒟' c c' g x y (w, z) / F₀ z ∈ Complex.slitPlane := by
    refine ((isCompact_closedBall _ _).diff isOpen_ball).eventually_forall_of_forall_eventually
      (P := fun w z => neckRead 𝒟 𝒟' c c' g x y (w, z) / F₀ z ∈ Complex.slitPlane) fun z hz => ?_
    obtain ⟨b1, b2, b3⟩ := hF₀ne z hz
    have b4 : ContinuousAt (fun p : P × ℂ => neckRead 𝒟 𝒟' c c' g x y p / F₀ p.2) (w₀, z) :=
      (h4.self_of_nhds z hz).continuousAt.div (ContinuousAt.comp (g := F₀)
        ((hF₀1 z b1).differentiableAt (isOpen_ball.mem_nhds b1)).continuousAt continuousAt_snd) b3
    refine b4.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds ?_)
    change F₀ z / F₀ z ∈ _
    rw [div_self b3]; exact Complex.one_mem_slitPlane
  filter_upwards [h4, h5] with w a1 a2 z hz
  have hz' : z ∈ closedBall (0 : ℂ) ρ₁ \ ball 0 ρ₀ :=
    ⟨mem_closedBall_zero_iff.2 hz.2.le, fun h => absurd (mem_ball_zero_iff.1 h) (not_lt.2 hz.1.le)⟩
  obtain ⟨b1, b2, b3⟩ := hF₀ne z hz'
  refine ⟨?_, ?_⟩
  · have c1 : ContDiffAt ℝ ∞ (fun p : P × ℂ => l₀ p.2) (w, z) :=
      ContDiffAt.comp (g := l₀) (w, z) (smooth_of_holo isOpen_ball hl₀ b1) contDiffAt_snd
    have c2 : ContDiffAt ℝ ∞ (fun p : P × ℂ => F₀ p.2) (w, z) :=
      ContDiffAt.comp (g := F₀) (w, z) (smooth_of_holo isOpen_ball hF₀1 b1) contDiffAt_snd
    have c3 : ContDiffAt ℝ ∞ (fun p : P × ℂ => neckRead 𝒟 𝒟' c c' g x y p / F₀ p.2) (w, z) :=
      ((a1 z hz').mul (c2.inv b3)).congr_of_eventuallyEq (Eventually.of_forall fun _ => div_eq_mul_inv _ _)
    exact c1.add (ContDiffAt.comp (g := Complex.log) (w, z)
      ((Complex.contDiffAt_log (n := ∞) (a2 z hz')).restrict_scalars ℝ) c3)
  · rw [Complex.exp_add, hl₀e z b1, hq1 z b2, Complex.exp_log (Complex.slitPlane_ne_zero (a2 z hz'))]
    field_simp

/-- The reading is holomorphic in `z`. -/
lemma differentiableAt_neckRead {w : P} (hiso : ∃ (k : AlmostComplexStructure E2 X.S) (hk : 𝒟.AgreesOn k)
    (k' : AlmostComplexStructure E2 Y.S) (hk' : 𝒟'.AgreesOn k')
    (φ : (𝒟.glueC (c w) k hk).Iso (𝒟'.glueC (c' w) k' hk')), ∀ ζ, φ.φ ζ = g w ζ) {x : nodalPts X} {y : nodalPts Y}
    {O : Set ℂ} (hO : IsOpen O) (hO1 : ∀ z ∈ O, ‖z‖ < 1 ∧ 𝒟.pt x z ∈ 𝒟.dom (c w) ∧
      g w (𝒟.proj (c w) (𝒟.pt x z)) ∈ (𝒟'.annulusChart (c' w) y).source) {z : ℂ} (hz : z ∈ O) :
    DifferentiableAt ℂ (fun z => neckRead 𝒟 𝒟' c c' g x y (w, z)) z := by
  obtain ⟨k, hk, k', hk', φ, hφ⟩ := hiso
  have a1 : ∀ z ∈ O, z ∈ (𝒟.annulusChart (c w) x).target ∧
      (𝒟.annulusChart (c w) x).symm z = 𝒟.proj (c w) (𝒟.pt x z) := fun z hz => by
    obtain ⟨hz1, hd, -⟩ := hO1 z hz
    have b1 : 𝒟.proj (c w) (𝒟.pt x z) ∈ (𝒟.annulusChart (c w) x).source :=
      mem_annulusChart_iff.2 ⟨_, hd, pt_mem_disk hz1.le hz1, rfl⟩
    have b2 : 𝒟.annulusChart (c w) x (𝒟.proj (c w) (𝒟.pt x z)) = z := by
      rw [annulusChart_proj hd (pt_mem_disk hz1.le hz1), chart_pt hz1.le]
    have b3 := (𝒟.annulusChart (c w) x).map_source b1
    have b4 := (𝒟.annulusChart (c w) x).left_inv b1
    rw [b2] at b3 b4
    exact ⟨b3, b4⟩
  have hφ' : ∀ ζ, φ.φ ζ = g w ζ := hφ
  refine (transition_differentiableAt (annulusChart_hol hk) (annulusChart_hol hk') φ (a1 z hz).1
    (by rw [(a1 z hz).2, hφ']; exact (hO1 z hz).2.2)).congr_of_eventuallyEq ?_
  filter_upwards [hO.mem_nhds hz] with v hv
  rw [(a1 v hv).2, hφ']; rfl

/-- **The family in the necks**: in the coordinates `z` of the necks at `x` and `y` the map `g_w` is
`z ↦ z exp(A(w) + U(w, z, c_x(w)/z))` with smooth functions `A` and `U`, `U(w, 0, 0) = 0`, and
`c'_y(w) = c_x(w) exp(B(w))`. -/
theorem IsoFamilyAt.exists_neck_factor [FiniteDimensional ℝ P] (h : IsoFamilyAt 𝒟 𝒟' c c' g f w₀)
    (hs : ∀ᶠ w in 𝓝 w₀, CoreSmoothAt 𝒟 𝒟' id c c' g w ∧ SmoothPar id c' w) {x : nodalPts X} {y : nodalPts Y}
    (h0 : (c w₀).at' x = 0) (h0' : (c' w₀).at' y = 0)
    (hxy : g w₀ (𝒟.proj (c w₀) x.1) = 𝒟'.proj (c' w₀) y.1)
    (hxy' : g w₀ (𝒟.proj (c w₀) (partner x).1) = 𝒟'.proj (c' w₀) (partner y).1) :
    ∃ (A B : P → ℂ) (U : P × (ℂ × ℂ) → ℂ) (ρ : ℝ), 0 < ρ ∧ ρ < 1 ∧ (∀ᶠ w in 𝓝 w₀, ContDiffAt ℝ ∞ A w) ∧
      (∀ᶠ w in 𝓝 w₀, ContDiffAt ℝ ∞ B w) ∧ (∀ᶠ z in 𝓝 (w₀, (0 : ℂ × ℂ)), ContDiffAt ℝ ∞ U z) ∧
      (∀ w, U (w, 0) = 0) ∧ ∀ᶠ w in 𝓝 w₀, ((c w).at' x = 0 ↔ (c' w).at' y = 0) ∧
        (c' w).at' y = (c w).at' x * Complex.exp (B w) ∧
        ∀ z : ℂ, ‖z‖ < ρ → ((c w).at' x ≠ 0 → ‖(c w).at' x‖ / ρ < ‖z‖) → 𝒟.pt x z ∈ 𝒟.dom (c w) ∧
          g w (𝒟.proj (c w) (𝒟.pt x z)) ∈ (𝒟'.annulusChart (c' w) y).source ∧
          neckRead 𝒟 𝒟' c c' g x y (w, z) = z * Complex.exp (A w + U (w, (z, (c w).at' x / z))) := by
  have h1' : (c w₀).at' (partner x) = 0 := by rwa [(c w₀).at_partner]
  have h1'' : (c' w₀).at' (partner y) = 0 := by rwa [(c' w₀).at_partner]
  obtain ⟨r₁, hr₁, hL₁⟩ := h.exists_log_read hs h0 h0' hxy
  obtain ⟨r₂, hr₂, hL₂⟩ := h.exists_log_read hs h1' h1'' hxy'
  obtain ⟨r₃, hr₃, hN⟩ := h.exists_neck_image h0 (y := y) (by
    rw [hxy]; exact mem_annulusChart_iff.2 ⟨_, (nodal_mem_dom_iff y).2 h0', self_mem_disk y one_pos, rfl⟩)
  set ρ₁ := min r₁ (min r₂ r₃) / 2 with hρ₁
  have hm : 0 < min r₁ (min r₂ r₃) := by positivity
  have hρ₁0 : 0 < ρ₁ := by positivity
  have hlt : ρ₁ < min r₁ (min r₂ r₃) := by rw [hρ₁]; linarith
  have hlt₁ : ρ₁ < r₁ := hlt.trans_le (min_le_left _ _)
  have hlt₂ : ρ₁ < r₂ := hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hlt₃ : ρ₁ ≤ r₃ := (hlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
  obtain ⟨hρ₁1, hN'⟩ := hN ρ₁ hρ₁0 hlt₃
  obtain ⟨Lp, hLp⟩ := hL₁ (ρ₁ / 4) ρ₁ (by positivity) hlt₁
  obtain ⟨Lm, hLm⟩ := hL₂ (ρ₁ / 4) ρ₁ (by positivity) hlt₂
  set ρ := ρ₁ / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρρ : ρ < ρ₁ := by rw [hρ]; linarith
  have hρρ₀ : ρ₁ / 4 < ρ := by rw [hρ]; linarith
  -- the Cauchy integrals
  have smooth : ∀ L : P × ℂ → ℂ, (∀ᶠ w in 𝓝 w₀, ∀ z ∈ ann (ρ₁ / 4) ρ₁, ContDiffAt ℝ ∞ L (w, z)) →
      ∀ᶠ w in 𝓝 w₀, ∀ z : ℂ, ‖z‖ < ρ →
        ContDiffAt ℝ ∞ (fun p : P × ℂ => cauchyC ρ (fun ξ => L (p.1, ξ)) p.2) (w, z) := fun L hL => by
    obtain ⟨O, hO, hOo, hw₀⟩ := _root_.eventually_nhds_iff.1 hL
    filter_upwards [hOo.mem_nhds hw₀] with w hw z hz
    refine contDiffAt_cauchyC (hOo.prod (isOpen_ann (ρ₁ / 4) ρ₁))
      (fun p hp => (hO p.1 hp.1 p.2 hp.2).contDiffWithinAt) (fun ξ hξ => ⟨hw, ?_⟩) hz
    rw [mem_sphere_zero_iff_norm] at hξ
    exact ⟨by rw [hξ]; exact hρρ₀, by rw [hξ]; exact hρρ⟩
  have sp := smooth Lp (hLp.mono fun w hw z hz => (hw z hz).1)
  have sm := smooth Lm (hLm.mono fun w hw z hz => (hw z hz).1)
  set Cp : P × ℂ → ℂ := fun p => cauchyC ρ (fun ξ => Lp (p.1, ξ)) p.2 with hCp
  set Cm : P × ℂ → ℂ := fun p => cauchyC ρ (fun ξ => Lm (p.1, ξ)) p.2 with hCm
  have h00 : ‖(0 : ℂ)‖ < ρ := by simpa using hρ0
  have hi : ∀ w : P, ContDiffAt ℝ ∞ (fun w : P => (w, (0 : ℂ))) w := fun w => contDiffAt_id.prodMk contDiffAt_const
  refine ⟨fun w => Cp (w, 0), fun w => Cp (w, 0) + Cm (w, 0),
    fun p => Cp (p.1, p.2.1) - Cp (p.1, 0) - (Cm (p.1, p.2.2) - Cm (p.1, 0)), ρ, hρ0, hρρ.trans hρ₁1, ?_, ?_, ?_,
    fun w => by simp, ?_⟩
  · filter_upwards [sp] with w a1 using ContDiffAt.comp (g := Cp) w (a1 0 h00) (hi w)
  · filter_upwards [sp, sm] with w a1 a2 using
      (ContDiffAt.comp (g := Cp) w (a1 0 h00) (hi w)).add (ContDiffAt.comp (g := Cm) w (a2 0 h00) (hi w))
  · have k1 : ∀ᶠ p : P × (ℂ × ℂ) in 𝓝 (w₀, (0 : ℂ × ℂ)), ‖p.2.1‖ < ρ ∧ ‖p.2.2‖ < ρ := by
      have a1 : ContinuousAt (fun p : P × (ℂ × ℂ) => ‖p.2.1‖) (w₀, (0 : ℂ × ℂ)) := by fun_prop
      have a2 : ContinuousAt (fun p : P × (ℂ × ℂ) => ‖p.2.2‖) (w₀, (0 : ℂ × ℂ)) := by fun_prop
      exact (a1.eventually (gt_mem_nhds (by simpa using hρ0))).and (a2.eventually (gt_mem_nhds (by simpa using hρ0)))
    have k2 : ContinuousAt (Prod.fst : P × (ℂ × ℂ) → P) (w₀, 0) := continuousAt_fst
    filter_upwards [k1, k2.eventually sp, k2.eventually sm] with p a1 a2 a3
    have b1 : ContDiffAt ℝ ∞ (fun p : P × (ℂ × ℂ) => (p.1, p.2.1)) p :=
      contDiffAt_fst.prodMk (contDiffAt_fst.comp p contDiffAt_snd)
    have b2 : ContDiffAt ℝ ∞ (fun p : P × (ℂ × ℂ) => (p.1, p.2.2)) p :=
      contDiffAt_fst.prodMk (contDiffAt_snd.comp p contDiffAt_snd)
    have b3 : ContDiffAt ℝ ∞ (fun p : P × (ℂ × ℂ) => (p.1, (0 : ℂ))) p := contDiffAt_fst.prodMk contDiffAt_const
    exact ((ContDiffAt.comp (g := Cp) p (a2 _ a1.1) b1).sub (ContDiffAt.comp (g := Cp) p (a2 0 h00) b3)).sub
      ((ContDiffAt.comp (g := Cm) p (a3 _ a1.2) b2).sub (ContDiffAt.comp (g := Cm) p (a3 0 h00) b3))
  -- the formula
  have hcs : ∀ᶠ w in 𝓝 w₀, ‖(c w).at' x‖ < ρ₁ / 4 * (ρ₁ / 4) :=
    (continuousAt_at' h.cont x).norm.eventually (gt_mem_nhds (by simp only [h0, norm_zero]; positivity))
  filter_upwards [hLp, hLm, hN', hcs, h.at_eq_zero_iff h0 h0' hxy, h.iso] with w a1 a2 a3 a4 a5 a6
  have Lpc : ContinuousOn (fun ξ => Lp (w, ξ)) (ann (ρ₁ / 4) ρ₁) := fun z hz =>
    (ContinuousAt.comp (g := Lp) (a1 z hz).1.continuousAt (by fun_prop : ContinuousAt (fun ξ : ℂ => (w, ξ)) z)).continuousWithinAt
  have Lmc : ContinuousOn (fun ξ => Lm (w, ξ)) (ann (ρ₁ / 4) ρ₁) := fun z hz =>
    (ContinuousAt.comp (g := Lm) (a2 z hz).1.continuousAt (by fun_prop : ContinuousAt (fun ξ : ℂ => (w, ξ)) z)).continuousWithinAt
  refine ⟨a5, ?_⟩
  by_cases hc0 : (c w).at' x = 0
  · -- the nodal pair is not glued
    have hc0' := a5.1 hc0
    have b1 : ∀ z : ℂ, ‖z‖ < ρ₁ → 𝒟.pt x z ∈ 𝒟.dom (c w) ∧
        g w (𝒟.proj (c w) (𝒟.pt x z)) ∈ (𝒟'.annulusChart (c' w) y).source := fun z hz =>
      a3 z hz fun h => absurd hc0 h
    have b2 : g w (𝒟.proj (c w) x.1) = 𝒟'.proj (c' w) y.1 := by
      obtain ⟨k, hk, k', hk', φ, hφ⟩ := a6
      have d2 := (b1 0 (by simpa using hρ₁0)).2
      rw [pt_zero] at d2
      have d3 : g w (𝒟.proj (c w) x.1) ∈ nodalPts (𝒟'.glueC (c' w) k' hk') := by
        have := (nodalMap φ ⟨_, (mem_nodalPts_glueC hk).2 ⟨x, hc0, rfl⟩⟩).2
        rwa [nodalMap_coe, hφ] at this
      obtain ⟨y', hy', hy2⟩ := (mem_nodalPts_glueC hk').1 d3
      obtain ⟨p, hp1, hp2, hp3⟩ := mem_annulusChart_iff.1 d2
      have d4 : y'.1 = p := (proj_nodal_eq_iff hy' hp1).1 (hy2.trans hp3.symm)
      rw [← d4] at hp2
      rw [← hy2, eq_of_nodal_mem (disk_subset_cdisk _ _ hp2)]
    obtain ⟨hF0, hF1, hF2, hF3⟩ := neckRead_unglued a6 hc0 hc0' b2 hρ₁1 hρ₁0 b1
    set F₀ : ℂ → ℂ := fun z => neckRead 𝒟 𝒟' c c' g x y (w, z) with hF₀
    have hF0' : F₀ 0 = 0 := hF0
    have hq : DifferentiableOn ℂ (dslope F₀ 0) (ball 0 ρ₁) :=
      (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self hρ₁0))).2 hF1
    have hq1 : ∀ z : ℂ, z ≠ 0 → dslope F₀ 0 z = F₀ z / z := fun z hz => by
      rw [dslope_of_ne _ hz, slope_def_field, hF0', sub_zero, sub_zero]
    refine ⟨by rw [hc0', hc0, zero_mul], fun z hz _ => ⟨(b1 z (hz.trans hρρ)).1, (b1 z (hz.trans hρρ)).2, ?_⟩⟩
    by_cases hz0 : z = 0
    · rw [hz0, zero_mul]; exact hF0
    have key := laurent_split_zero (by positivity) hρρ₀ hρρ hq (fun z hz => by
      by_cases hz0 : z = 0
      · rw [hz0, dslope_same]; exact hF3
      · rw [hq1 z hz0]; exact div_ne_zero (hF2 z hz hz0) hz0) Lpc (fun z hz => by
        rw [(a1 z hz).2, hq1 z (norm_pos_iff.1 ((by positivity : 0 < ρ₁ / 4).trans hz.1))]) hz
    rw [hq1 z hz0, div_eq_iff hz0] at key
    rw [hc0, zero_div]
    change F₀ z = _
    rw [key, mul_comm]
    congr 2
    change Cp (w, z) = Cp (w, 0) + (Cp (w, z) - Cp (w, 0) - (Cm (w, 0) - Cm (w, 0)))
    ring
  · -- the nodal pair is glued
    have hc0' : (c' w).at' y ≠ 0 := fun h => hc0 (a5.2 h)
    have b1 : ∀ z ∈ ann (‖(c w).at' x‖ / ρ₁) ρ₁, ‖z‖ < 1 ∧ 𝒟.pt x z ∈ 𝒟.dom (c w) ∧
        g w (𝒟.proj (c w) (𝒟.pt x z)) ∈ (𝒟'.annulusChart (c' w) y).source := fun z hz =>
      ⟨hz.2.trans hρ₁1, a3 z hz.2 fun _ => hz.1⟩
    have hcp : 0 < ‖(c w).at' x‖ := norm_pos_iff.2 hc0
    have hz0 : ∀ z ∈ ann (‖(c w).at' x‖ / ρ₁) ρ₁, z ≠ 0 := fun z hz =>
      norm_pos_iff.1 ((div_pos hcp hρ₁0).trans hz.1)
    have b2 : ∀ z ∈ ann (‖(c w).at' x‖ / ρ₁) ρ₁, neckRead 𝒟 𝒟' c c' g x y (w, z) ≠ 0 := fun z hz h => by
      have := annulusChart_mul hc0' (b1 z hz).2.2
      rw [show 𝒟'.annulusChart (c' w) y (g w (𝒟.proj (c w) (𝒟.pt x z))) = 0 from h, zero_mul] at this
      exact hc0' this.symm
    have b3 : ∀ ζ ∈ ann (ρ₁ / 4) ρ₁, neckRead 𝒟 𝒟' c c' g x y (w, (c w).at' x / ζ) *
        neckRead 𝒟 𝒟' c c' g (partner x) (partner y) (w, ζ) = (c' w).at' y := fun ζ hζ => by
      have hζ0 : 0 < ‖ζ‖ := (by positivity : 0 < ρ₁ / 4).trans hζ.1
      have d1 : (c w).at' x / ζ ∈ ann (‖(c w).at' x‖ / ρ₁) ρ₁ := by
        simp only [ann, mem_ofPred_eq, norm_div]
        refine ⟨div_lt_div_of_pos_left hcp hζ0 hζ.2, ?_⟩
        rw [div_lt_iff₀ hζ0]; have := hζ.1; nlinarith
      have d2 := relAt_pt (𝒟 := 𝒟) (c := c w) (x := x) hc0 (b1 _ d1).1 (hζ.2.trans hρ₁1)
        (div_mul_cancel₀ _ (norm_pos_iff.1 hζ0))
      have d3 := annulusChart_mul hc0' (b1 _ d1).2.2
      rw [← d3]
      simp only [neckRead]
      rw [d2.proj_eq]
    obtain ⟨e1, e2⟩ := laurent_split (by positivity) hρρ₀ hρρ hc0 a4
      (q := fun z => neckRead 𝒟 𝒟' c c' g x y (w, z) / z) (Lp := fun ξ => Lp (w, ξ)) (Lm := fun ξ => Lm (w, ξ))
      (K := (c' w).at' y / (c w).at' x) (fun z hz => ((differentiableAt_neckRead a6 (isOpen_ann _ _) b1 hz).div
        differentiableAt_id (hz0 z hz)).differentiableWithinAt) (fun z hz => div_ne_zero (b2 z hz) (hz0 z hz))
      Lpc Lmc (fun z hz => (a1 z hz).2) (fun ζ hζ => by
        have hζ0 : ζ ≠ 0 := norm_pos_iff.1 ((by positivity : 0 < ρ₁ / 4).trans hζ.1)
        rw [(a2 ζ hζ).2, ← b3 ζ hζ]; field_simp)
    refine ⟨?_, fun z hz hz' => ?_⟩
    · rw [div_eq_iff hc0] at e1; rw [e1, mul_comm]
    · have hz2 : z ∈ ann (‖(c w).at' x‖ / ρ) ρ := ⟨hz' hc0, hz⟩
      have hz1 : z ∈ ann (‖(c w).at' x‖ / ρ₁) ρ₁ :=
        ⟨(div_lt_div_of_pos_left hcp hρ0 hρρ).trans hz2.1, hz.trans hρρ⟩
      refine ⟨(b1 z hz1).2.1, (b1 z hz1).2.2, ?_⟩
      have e3 := e2 z hz2
      rw [div_eq_iff (hz0 z hz1)] at e3
      rw [e3, mul_comm]
      congr 2
      change Cp (w, z) - Cm (w, (c w).at' x / z) + Cm (w, 0) =
        Cp (w, 0) + (Cp (w, z) - Cp (w, 0) - (Cm (w, (c w).at' x / z) - Cm (w, 0)))
      ring

/-- **The normal form of the family in the necks** (Memoir (5.4)): let `c_x(w) = c(a(w))`, `c'_y(w) = c(b(w))` with
gluing parameters `a(w)`, `b(w)`, `a(w₀) = 0`.  In the polar coordinates of the necks at `x` and `y` the map `g_w` is
`(s, t) ↦ (s, t) + d(w) + r(w, (s, t))` for `S ≤ s ≤ R(a(w))/2 + Δ`, where `d` and `r` satisfy the hypotheses of
Theorem 5.1; the difference of the gluing lengths is bounded. -/
theorem IsoFamilyAt.exists_neck_normalForm [FiniteDimensional ℝ P] (h : IsoFamilyAt 𝒟 𝒟' c c' g f w₀)
    (hs : ∀ᶠ w in 𝓝 w₀, CoreSmoothAt 𝒟 𝒟' id c c' g w ∧ SmoothPar id c' w) {x : nodalPts X} {y : nodalPts Y}
    {a b : P → ℂ} (ha : ∀ᶠ w in 𝓝 w₀, ContDiffAt ℝ ∞ a w) (ha0 : a w₀ = 0)
    (hca : ∀ w, (c w).at' x = gluingConst (a w)) (hcb : ∀ w, (c' w).at' y = gluingConst (b w))
    (hxy : g w₀ (𝒟.proj (c w₀) x.1) = 𝒟'.proj (c' w₀) y.1)
    (hxy' : g w₀ (𝒟.proj (c w₀) (partner x).1) = 𝒟'.proj (c' w₀) (partner y).1) (hb0 : b w₀ = 0) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    {N : Set P} (hN : N ∈ 𝓝 w₀) :
    ∃ (d : P → ℝ × ℝ) (M : ℝ), ContDiff ℝ ∞ d ∧ ∀ S₀, ∃ S ≥ S₀, ∃ δ > 0, ∃ r : P × (ℝ × ℝ) → ℝ × ℝ, ball w₀ δ ⊆ N ∧
      Comp51.c51_NormalForm (ball w₀ δ) d r ∧ ∀ w ∈ ball w₀ δ, (a w = 0 ↔ b w = 0) ∧ (∀ p, ‖r (w, p)‖ ≤ 1) ∧
        (a w ≠ 0 → |Neck.glLength (b w) - Neck.glLength (a w)| ≤ M) ∧ ∀ p : ℝ × ℝ, S ≤ p.1 →
          (a w ≠ 0 → p.1 ≤ Neck.glLength (a w) / 2 + Δ) → 𝒟.pos x p ∈ 𝒟.dom (c w) ∧
            0 < (Comp51.c51_nf d r (w, p)).1 ∧ 𝒟'.pos y (Comp51.c51_nf d r (w, p)) ∈ 𝒟'.dom (c' w) ∧
            g w (𝒟.proj (c w) (𝒟.pos x p)) = 𝒟'.proj (c' w) (𝒟'.pos y (Comp51.c51_nf d r (w, p))) := by
  have h0 : (c w₀).at' x = 0 := by rw [hca, ha0, gluingConst_zero]
  have h0' : (c' w₀).at' y = 0 := by rw [hcb, hb0, gluingConst_zero]
  obtain ⟨A, B, U, ρ, hρ, hρ1, hA, hB, hU, hU0, hF⟩ := h.exists_neck_factor hs h0 h0' hxy hxy'
  set M : ℝ := (‖B w₀‖ + 1) / (2 * Real.pi) with hM
  have hBc : ∀ᶠ w in 𝓝 w₀, ‖B w‖ < ‖B w₀‖ + 1 :=
    hB.self_of_nhds.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨d, hd, hS⟩ := exists_normalForm ha ha0 hA hU (Eventually.of_forall hU0) hΔ (ρ := ρ / 2) (by positivity)
    (hF.and (hBc.and hN) : {w | _} ∈ 𝓝 w₀)
  refine ⟨d, M, hd, fun S₀ => ?_⟩
  obtain ⟨S, hSS, δ, hδ, r, hsub, hNF, hr⟩ := hS S₀
  refine ⟨S, hSS, δ, hδ, r, fun w hw => (hsub hw).2.2, hNF, fun w hw => ?_⟩
  obtain ⟨⟨h1, h2, h3⟩, h4, -⟩ := hsub hw
  obtain ⟨hr1, hr2⟩ := hr w hw
  have hab : a w = 0 ↔ b w = 0 := by
    rw [hca, hcb, gluingConst_eq_zero_iff, gluingConst_eq_zero_iff] at h1; exact h1
  refine ⟨hab, hr1, fun haw => ?_, fun p hp1 hp2 => ?_⟩
  · -- the gluing lengths
    have hbw : b w ≠ 0 := fun h => haw (hab.2 h)
    have e1 := congrArg norm h2
    rw [hcb, hca, norm_mul, norm_gluingConst haw, norm_gluingConst hbw, Complex.norm_exp, ← Real.exp_add,
      Real.exp_eq_exp] at e1
    have hpi := Real.pi_pos
    have e2 : Neck.glLength (b w) - Neck.glLength (a w) = -(B w).re / (2 * Real.pi) := by
      rw [eq_div_iff (by positivity)]; linarith
    rw [e2, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.pi), hM]
    exact div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans h4.le) (by positivity)
  · obtain ⟨b1, b2, b3⟩ := hr2 p hp1 hp2
    have hz0 : 0 < ‖expPolar p‖ := norm_pos_iff.2 (expPolar_ne_zero' _)
    obtain ⟨c1, c2, c3⟩ := h3 (expPolar p) (b1.trans_lt (by linarith)) fun _ => by
      rw [norm_div, div_le_iff₀ hz0] at b2
      rw [div_lt_iff₀ hρ, hca]
      nlinarith
    rw [hca, ← b3] at c3
    obtain ⟨q, q1, q2, q3⟩ := mem_annulusChart_iff.1 c2
    have c4 : 𝒟'.chart y q = expPolar (Comp51.c51_nf d r (w, p)) := by
      rw [← c3, neckRead, ← annulusChart_proj q1 q2]; exact congrArg _ q3
    have c5 : 𝒟'.pos y (Comp51.c51_nf d r (w, p)) = q := by
      rw [SmallDiskStructure.pos, ← c4, pt_chart q2.1]
    refine ⟨c1, ?_, by rw [c5]; exact q1, by rw [c5]; exact q3.symm⟩
    have c6 := q2.2
    rw [c4, norm_expPolar', Real.exp_lt_one_iff] at c6
    nlinarith [Real.pi_pos]

end Read

end GWMemoir.General
