import GWMemoir.General.GluedSections
import GWMemoir.General.ExponentialSection
import GWMemoir.General.DiskSymmetry

/-!
# Symmetries of the glued maps, and the sections determined by them

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1, Definition 3.11 and the end
of the proofs of Propositions 3.10 and 3.12 (pp. 68–70).

Let `𝒟` be a small disk structure on an arbitrary nodal surface, and `⊕_c f : S_c → Q` the glued map.

* **`gluedMap_glueCIso`**: if `g : S → S'` is an isomorphism which maps the discs onto the discs, if
  `f' ∘ g = f` and `c' = g ∗ c`, then `(⊕_{c'} f') ∘ g_c = ⊕_c f` for the canonical isomorphism
  `g_c : S_c → S'_{c'}`.
* **`gluedMap_expMap_eq`**: `⊕_a exp_u(η) = exp_{⊕_a u}(⊕_a η)` on all of `S_a`, with the glued section
  `⊕_a η` of `GWMemoir.General.GluedSections`.
* **`eq_of_gluedMap_expMap_eq`**: if `π_a η = η`, `π_a η' = η'` and
  `⊕_a exp_u(η) = ⊕_a exp_u(η')`, then `η = η'`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X Y : NodalSurface m}

/-- The fibre maps of the exponential map are injective on the domain `O`. -/
lemma vec_eq_of_ex_eq (L : LocalAddition E Q) {q : Q} {v w : E}
    (hv : (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ L.O) (hw : (⟨q, w⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ L.O)
    (h : L.ex ⟨q, v⟩ = L.ex ⟨q, w⟩) : v = w :=
  congrArg Subtype.val ((L.embedding q).injective (a₁ := ⟨v, hv⟩) (a₂ := ⟨w, hw⟩) h)

namespace SmallDiskStructure

section Symmetry

variable {𝒟 : SmallDiskStructure X} {𝒟' : SmallDiskStructure Y} {g : X.Iso Y}
  {c : PlumbingPar X} {c' : PlumbingPar Y} {k : AlmostComplexStructure E2 X.S}
  {k' : AlmostComplexStructure E2 Y.S} {hk : 𝒟.AgreesOn k} {hk' : 𝒟'.AgreesOn k'}
  {f : X.S → Q} {f' : Y.S → Q} {β : ℝ → ℝ} {ψ : nodalPts X → OpenPartialHomeomorph Q E}
  {ψ' : nodalPts Y → OpenPartialHomeomorph Q E}

lemma weight_mul_left {ρ σ c z : ℂ} (β : ℝ → ℝ) (hρ : ‖ρ‖ = 1) (hσ : ‖σ‖ = 1) :
    weight β (σ * c) (ρ * z) = weight β c z := by
  simp only [weight, radius, norm_mul, hρ, hσ, one_mul]

/-- The partner of a point of a neck is unique. -/
lemma relAt_right_unique {x : nodalPts X} {p q q' : X.S} (h : 𝒟.RelAt c x p q)
    (h' : 𝒟.RelAt c x p q') : q = q' := by
  have hz : 𝒟.chart x p ≠ 0 := left_ne_zero_of_mul (h.2.2.2 ▸ h.1)
  exact (𝒟.chart (partner x)).injOn h.2.2.1.1 h'.2.2.1.1
    (mul_left_cancel₀ hz (h.2.2.2.trans h'.2.2.2.symm))

/-- **The glued maps are equivariant**: `(⊕_{c'} f') ∘ g_c = ⊕_c f` if `f' ∘ g = f`, `c' = g ∗ c`. -/
theorem gluedMap_glueCIso (hg : MapsDisks g 𝒟 𝒟') (hc : Transports g 𝒟 𝒟' c c')
    (hgk : IsHolo g k k') (hβ : IsCutoff β) (hψ : 𝒟.GlueCharts ψ f) (hψ' : 𝒟'.GlueCharts ψ' f')
    (hf : ∀ p, f' (g.φ p) = f p) (hQ : ∀ x, ψ' (nodalMap g x) = ψ x) (ζ : 𝒟.Glued c) :
    𝒟'.gluedMap c' β ψ' f' ((glueCIso hk hk' hg hc hgk).φ ζ) = 𝒟.gluedMap c β ψ f ζ := by
  obtain ⟨p, hp, rfl⟩ := GluingRel.exists_rep (G := 𝒟.plumb c) ζ
  have e := glueCIso_proj (hk := hk) (hk' := hk') hg hc hgk hp
  refine (congrArg (𝒟'.gluedMap c' β ψ' f') e).trans ?_
  change _ = 𝒟.gluedMap c β ψ f (𝒟.proj c p)
  rw [gluedMap_proj hβ hψ' ((hc.mem_dom_iff hg p).2 hp), gluedMap_proj hβ hψ hp]
  by_cases h : ∃ x, c.at' x ≠ 0 ∧ p ∈ 𝒟.disk x 1
  · obtain ⟨x, h0, hx⟩ := h
    have h0' : c'.at' (nodalMap g x) ≠ 0 := fun h => h0 ((hc.at_eq_zero hg x).1 h)
    have hx' := (hg.apply_mem_disk_iff x).2 hx
    have hR := relAt_trans h0 hx ((mem_dom_iff (disk_subset_cdisk _ _ hx)).1 hp h0)
    have hR' := relAt_trans h0' hx' ((mem_dom_iff (disk_subset_cdisk _ _ hx')).1
      ((hc.mem_dom_iff hg p).2 hp) h0')
    have ht : 𝒟'.trans c' (nodalMap g x) (g.φ p) = g.φ (𝒟.trans c x p) :=
      relAt_right_unique hR' ((hc.relAt_iff hg x _ _).2 hR)
    rw [preGlue_of_mem h0 hx, preGlue_of_mem h0' hx', ht, hf, hf, hQ,
      hg.chart_apply x (disk_subset_cdisk _ _ hx), hc x,
      weight_mul_left β (hg.norm_rot x) (hg.norm_twist x)]
  · rw [preGlue_of_notMem fun x h0 hx => h ⟨x, h0, hx⟩, preGlue_of_notMem fun y h0 hy => ?_, hf]
    obtain ⟨x, rfl⟩ := nodalMap_surjective g y
    exact h ⟨x, fun h => h0 ((hc.at_eq_zero hg x).2 h), (hg.apply_mem_disk_iff x).1 hy⟩

end Symmetry

section Determined

open HolAtlas (rd rdInv rd_rdInv rdInv_rd)

variable {𝒟 : SmallDiskStructure X} {u : X.S → Q} {A : HolAtlas (E := E) X u} {β : ℝ → ℝ}
  {a : GluingPar X} {L : LocalAddition E Q} {η η' : Section E X}
  (h : 𝒟.IsGluingData A) (hβ : IsCutoff β) (hu : Continuous u)

include h hβ hu

/-- The reading of the glued section on a neck. -/
lemma rd_glueSection (hc : IsContSection u η) (hm : IsMatchingSection X η) {x : nodalPts X} {p : X.S}
    (h0 : a.toPlumbing.at' x ≠ 0) (hx : p ∈ 𝒟.disk x 1) (hp : p ∈ 𝒟.dom a.toPlumbing) :
    rd (A.neckQ x) (𝒟.gluedMap a.toPlumbing β A.neckQ u (𝒟.proj a.toPlumbing p))
      (𝒟.glueSection A β a η (𝒟.proj a.toPlumbing p)) =
        𝒟.glueRead a.toPlumbing β A.neckQ u η x p :=
  glueSection_neck h hβ hu hc hm (relAt_trans h0 hx ((mem_dom_iff (disk_subset_cdisk _ _ hx)).1 hp h0))

/-- **`⊕_a exp_u(η) = exp_{⊕_a u}(⊕_a η)`.** -/
theorem gluedMap_expMap_eq (hc : IsContSection u η) (hm : IsMatchingSection X η)
    (hs : 𝒟.SmallOnDisks L A.neckQ u η) (ζ : 𝒟.Glued a.toPlumbing) :
    𝒟.gluedMap a.toPlumbing β A.neckQ (expMap L u η) ζ =
      L.ex ⟨𝒟.gluedMap a.toPlumbing β A.neckQ u ζ, 𝒟.glueSection (E := E) A β a η ζ⟩ := by
  obtain ⟨p, hp, rfl⟩ := GluingRel.exists_rep (G := 𝒟.plumb a.toPlumbing) ζ
  change 𝒟.gluedMap a.toPlumbing β A.neckQ (expMap L u η) (𝒟.proj a.toPlumbing p) =
    L.ex ⟨𝒟.gluedMap a.toPlumbing β A.neckQ u (𝒟.proj a.toPlumbing p),
      𝒟.glueSection (E := E) A β a η (𝒟.proj a.toPlumbing p)⟩
  rcases core_or_disk (a := a) h p with hz | ⟨x, h0, hx⟩
  · have hz' := (HolAtlas.mem_glueCore_iff_disk h).1 hz
    rw [gluedMap_expMap_core hβ hs hz', gluedMap_core hβ hs.charts hz',
      glueSection_core h hβ hu hc hm hz]
    rfl
  · rw [gluedMap_expMap_neck hβ hs h0 hx hp, ← rd_glueSection h hβ hu hc hm h0 hx hp,
      rdInv_rd (A.neckQ_mem x) (gluedMap_mem_source h hβ h0 hp hx)]

/-- **A section with `π_a η = η` is determined by the glued map `⊕_a exp_u(η)`** (end of the proof of
Proposition 3.12): on the core the maps are `exp_u(η)`, whose fibre maps are injective; on the necks
they determine `⊕_a η`, and `η = π_a η` is determined by `⊕_a η`. -/
theorem eq_of_gluedMap_expMap_eq {σ : ℝ} {T : Set X.S} (hD : A.DeepNecks σ T)
    (hσ : HolAtlas.SmallFor σ a.1) (hun : ∀ x y, s(x, y) ∈ X.nodes → u x = u y)
    (hη : η ∈ HolAtlas.fixedSections hD hσ hβ hu) (hη' : η' ∈ HolAtlas.fixedSections hD hσ hβ hu)
    (hO : InDomain L u η) (hO' : InDomain L u η')
    (hs : 𝒟.SmallOnDisks L A.neckQ u η) (hs' : 𝒟.SmallOnDisks L A.neckQ u η')
    (he : ∀ ζ, 𝒟.gluedMap a.toPlumbing β A.neckQ (expMap L u η) ζ =
      𝒟.gluedMap a.toPlumbing β A.neckQ (expMap L u η') ζ) : η = η' := by
  have key : 𝒟.glueSection A β a η = 𝒟.glueSection A β a η' := by
    funext ζ
    obtain ⟨p, hp, rfl⟩ := GluingRel.exists_rep (G := 𝒟.plumb a.toPlumbing) ζ
    change 𝒟.glueSection A β a η (𝒟.proj a.toPlumbing p) =
      𝒟.glueSection A β a η' (𝒟.proj a.toPlumbing p)
    have hep := he (𝒟.proj a.toPlumbing p)
    rcases core_or_disk (a := a) h p with hz | ⟨x, h0, hx⟩
    · have hz' := (HolAtlas.mem_glueCore_iff_disk h).1 hz
      rw [gluedMap_expMap_core hβ hs hz', gluedMap_expMap_core hβ hs' hz'] at hep
      rw [glueSection_core h hβ hu hη.1 hη.2.1 hz, glueSection_core h hβ hu hη'.1 hη'.2.1 hz]
      exact vec_eq_of_ex_eq L (hO p) (hO' p) hep
    · have h1 := congrArg (A.neckQ x) hep
      rw [chart_gluedMap_expMap hβ hs h0 hx hp, chart_gluedMap_expMap hβ hs' h0 hx hp,
        add_right_inj, ← rd_glueSection h hβ hu hη.1 hη.2.1 h0 hx hp,
        ← rd_glueSection h hβ hu hη'.1 hη'.2.1 h0 hx hp] at h1
      have hsrc := gluedMap_mem_source h hβ h0 hp hx
      exact HolAtlas.rd_injective (A.neckQ_mem x) hsrc h1
  have hk : 𝒟.AgreesOn X.j := fun _ _ _ => rfl
  exact congrArg Subtype.val ((glueSectionEquiv h hβ hD hσ hk hu hun).injective
    (a₁ := ⟨η, hη⟩) (a₂ := ⟨η', hη'⟩) (Subtype.ext key))

end Determined

end SmallDiskStructure

end GWMemoir.General
