import GWMemoir.General.GluedLocalClasses

/-!
# Sections over the glued surface along the glued map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the gluing `⊕_a`), §3.3,
p. 68, and §3.6, p. 91: the sections `⊕_a η` along the glued map `⊕_a u` over the finished noded
surface `S_a`.

Let `𝒟` be a small disk structure on an arbitrary nodal surface, `a` a gluing parameter, `k` an
almost complex structure with `k = j` on the discs, and `w = ⊕_a u : S_a → Q` the glued map, formed
in the charts of `Q` at the nodal values, which are onto `E`.  The description of the sections over
`S_a` by a section over the core and by the readings on the necks (`HolAtlas.gluedSections`) is
identified with the sections along `w` over the noded surface `𝒟.glue a k`.

## Main results

* `SmallDiskStructure.ptClass_proj_iff`: the class at a point of `S_a` is the class on `S°`.
* `SmallDiskStructure.contSections w`: the continuous sections along a map with equal values at the
  nodal pairs.
* `SmallDiskStructure.readSec`: the restriction of a section over `S_a` to the core and its readings
  on the necks; `SmallDiskStructure.descSec`: the section over `S_a` with given restrictions.
* **`SmallDiskStructure.gluedSectionsEquiv`**: these are inverse linear bijections between the
  continuous sections along `w` with equal values at the remaining nodal pairs and `gluedSections`.
* **`SmallDiskStructure.secClass_descSec_iff`**: the classes `H^k_loc` off the remaining nodal
  points and `(k, δ)` at them correspond.
* **`SmallDiskStructure.glueSectionEquiv`**: `⊕_a` as a linear bijection from `{η | π_a η = η}` onto
  the sections along `w`; **`SmallDiskStructure.glueSection_core`**, `glueSection_neck`: its values;
  **`SmallDiskStructure.secClass_glueSection_iff`**: its levels.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory Module Metric
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open Neck (IsCutoff βa F3 glLength glTwist)
open P1soHolChart

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {k : ℕ} {δ : ℝ}

/-- **The continuous sections along `w` with equal values at the nodal pairs.** -/
def contSections (X : NodalSurface m) (w : X.S → Q) : Submodule ℝ (Section E X) where
  carrier := {η | IsContSection w η ∧ IsMatchingSection X η}
  zero_mem' := ⟨fun x => by simpa using continuousAt_const, fun _ _ _ => rfl⟩
  add_mem' := by
    rintro η ξ ⟨h1, h2⟩ ⟨h1', h2'⟩
    exact ⟨fun x => ((h1 x).add (h1' x)).congr
      (Eventually.of_forall fun y => (map_add _ _ _).symm),
      fun x y h => congrArg₂ (· + ·) (h2 x y h) (h2' x y h)⟩
  smul_mem' := by
    rintro c η ⟨h1, h2⟩
    exact ⟨fun x => ((h1 x).const_smul c).congr
      (Eventually.of_forall fun y => (map_smul _ _ _).symm),
      fun x y h => congrArg (c • ·) (h2 x y h)⟩

namespace SmallDiskStructure

open HolAtlas (rd rdInv rd_rdInv rdInv_rd)

variable {𝒟 : SmallDiskStructure X} {A : HolAtlas (E := E) X u} {β : ℝ → ℝ} {a : GluingPar X}
  {κ : AlmostComplexStructure E2 X.S} {x : nodalPts X} {p q : X.S}

/-! ## 1. Classes on `S_a` and on `S°` -/

/-- The class at a remaining nodal point of `S_a` gives the class at the nodal point of `S`. -/
theorem nodeClass_of_proj {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {c : PlumbingPar X}
    (hκ : 𝒟.AgreesOn κ) {g : 𝒟.Glued c → F} (h0 : c.at' x = 0)
    (h : NodeClass (X := 𝒟.glueC c κ hκ) k δ g (𝒟.proj c x.1)) :
    NodeClass k δ (fun p => g (𝒟.proj c p)) x.1 := by
  set φ := (𝒟.chart x).restrOpen (𝒟.disk x 1) (isOpen_disk x 1) with hφ
  have hsrc : φ.source = 𝒟.disk x 1 := by
    rw [hφ, OpenPartialHomeomorph.restrOpen_source]; exact inter_eq_right.2 fun p hp => hp.1
  have ha : 𝒟.disk x 1 ⊆ 𝒟.away x := (disk_subset_cdisk _ _).trans (cdisk_subset_away x)
  have hd : φ.source ⊆ 𝒟.dom c := by rw [hsrc]; exact fun p hp => (away_spec h0 (ha hp)).1
  have hi : InjOn (𝒟.proj c) φ.source := by rw [hsrc]; exact (injOn_away h0).mono ha
  have hx : x.1 ∈ φ.source := by rw [hsrc]; exact self_mem_disk x one_pos
  have hφh : P1soHolChart X φ := P1soHolChart_restrOpen (𝒟.hol x) _
  have hh := pushChart_hol hd hi hκ (holChart_withJ hφh fun p hp =>
    hκ x p (disk_subset_cdisk _ _ (hsrc ▸ hp)))
  have h1 := h.read hh (by rw [pushChart_source]; exact ⟨_, hx, rfl⟩)
    ((pushChart_proj hd hi hx).trans (𝒟.zero x))
  exact ⟨φ, hφh, hx, 𝒟.zero x, h1⟩

/-- **The class at a point of `S_a`** is the class on `S°`. -/
theorem ptClass_proj_iff {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {c : PlumbingPar X}
    (hκ : 𝒟.AgreesOn κ) {g : 𝒟.Glued c → F} (hp : p ∈ 𝒟.dom c) :
    PtClass (X := 𝒟.glueC c κ hκ) k δ g (𝒟.proj c p) ↔
      PtClass k δ (fun p => g (𝒟.proj c p)) p := by
  refine ⟨fun h => ⟨fun hn => (hloc_proj_iff hp).1 (h.1 fun hn' => hn ?_), fun hn => ?_⟩,
    ptClass_proj hκ hp⟩
  · obtain ⟨y, h0, hy⟩ := (mem_nodalPts_glueC hκ).1 hn'
    exact (proj_nodal_eq_iff h0 hp).1 hy ▸ y.2
  · have h0 := (nodal_mem_dom_iff ⟨p, hn⟩).1 hp
    exact nodeClass_of_proj (x := ⟨p, hn⟩) hκ h0
      (h.2 ((mem_nodalPts_glueC hκ).2 ⟨⟨p, hn⟩, h0, rfl⟩))

/-- **The class of a section at a point of `S_a`** is the class on `S°`. -/
theorem secClassAt_proj_iff {c : PlumbingPar X} (hκ : 𝒟.AgreesOn κ) {w : 𝒟.Glued c → Q}
    {Z : 𝒟.Glued c → E} (hp : p ∈ 𝒟.dom c) :
    SecClassAt (X := 𝒟.glueC c κ hκ) w k δ Z (𝒟.proj c p) ↔
      SecClassAt (X := X) (fun p => w (𝒟.proj c p)) k δ (fun p => Z (𝒟.proj c p)) p :=
  exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ => ptClass_proj_iff hκ hp

/-- The class of a section depends only on the map and the section near the point. -/
lemma secClassAt_congr_both {u' : X.S → Q} {η η' : Section E X} (hu : u =ᶠ[𝓝 p] u')
    (e : η =ᶠ[𝓝 p] η') (h : SecClassAt u k δ η p) : SecClassAt u' k δ η' p := by
  obtain ⟨ψ, h1, h2, h3⟩ := h
  refine ⟨ψ, h1, by rwa [← hu.self_of_nhds], h3.congr ?_⟩
  filter_upwards [hu, e] with z hz hz'
  rw [hz, hz']

/-! ## 2. The glued map near the points of `S°` -/

section Map

variable (h : 𝒟.IsGluingData A) (hβ : IsCutoff β)

include h in
lemma preGlue_mem_source (h0 : a.toPlumbing.at' x ≠ 0) (hp : p ∈ 𝒟.disk x 1) :
    𝒟.preGlue a.toPlumbing β A.neckQ u p ∈ (A.neckQ x).source := by
  rw [preGlue_of_mem h0 hp]
  exact (A.neckQ x).map_target (by rw [h.onto]; trivial)

include h hβ in
lemma gluedMap_mem_source (h0 : a.toPlumbing.at' x ≠ 0) (hd : p ∈ 𝒟.dom a.toPlumbing)
    (hp : p ∈ 𝒟.disk x 1) :
    𝒟.gluedMap a.toPlumbing β A.neckQ u (𝒟.proj a.toPlumbing p) ∈ (A.neckQ x).source := by
  rw [gluedMap_proj hβ h.glueCharts hd]; exact preGlue_mem_source h h0 hp

include h hβ in
/-- Off the middle parts of the necks the glued map is `u`. -/
lemma gluedMap_near (hd : p ∈ 𝒟.dom a.toPlumbing)
    (hn : ∀ x, a.toPlumbing.at' x ≠ 0 → p ∈ 𝒟.disk x 1 →
      (logE (𝒟.chart x p)).1 ≤ HolAtlas.lenAt a.1 x / 2 - 1) :
    𝒟.gluedMap a.toPlumbing β A.neckQ u (𝒟.proj a.toPlumbing p) = u p := by
  rw [gluedMap_proj hβ h.glueCharts hd]
  refine preGlue_eq_self hβ h.glueCharts fun x h0 hx => ?_
  rw [radius_at h0, radius_eq_logE (relAt_of_mem_dom hd h0 hx).chart_ne_zero]
  exact hn x h0 hx

include h hβ in
/-- The glued map is continuous. -/
theorem continuous_gluedMap_of (hu : Continuous u) :
    Continuous (𝒟.gluedMap a.toPlumbing β A.neckQ u) :=
  (continuous_gluedMap_family (T := Unit) (H := fun _ => u) hβ (fun _ => h.glueCharts)
    (longNecks_toPlumbing a) (hu.comp continuous_snd)).comp
      (continuous_const.prodMk continuous_id : Continuous fun z : 𝒟.Glued a.toPlumbing => ((), z))

end Map

lemma mem_dom_of_core (h : 𝒟.IsGluingData A) {z : X.S} (hz : z ∈ A.glueCore a.1) :
    z ∈ 𝒟.dom a.toPlumbing := fun x h0 hx =>
  (HolAtlas.mem_glueCore_iff_disk h).1 hz x h0 (cdisk_subset_disk (a.toPlumbing.norm_lt x) hx)

/-- The points of the core and of the glued open discs. -/
lemma core_or_disk (h : 𝒟.IsGluingData A) (z : X.S) :
    z ∈ A.glueCore a.1 ∨ ∃ x, a.toPlumbing.at' x ≠ 0 ∧ z ∈ 𝒟.disk x 1 := by
  by_cases hx : ∃ x, a.toPlumbing.at' x ≠ 0 ∧ z ∈ 𝒟.disk x 1
  · exact Or.inr hx
  · exact Or.inl ((HolAtlas.mem_glueCore_iff_disk h).2 fun x h0 h' => hx ⟨x, h0, h'⟩)

/-! ## 3. The section over `S_a` with given restrictions -/

variable (𝒟 A β a) in
open Classical in
/-- The section over `S°` along the glued map with the readings `ζ`. -/
def preSec (ζ : Section E X × (nodalPts X → ℝ × ℝ → E)) (p : X.S) : E :=
  if h : ∃ x, a.toPlumbing.at' x ≠ 0 ∧ p ∈ 𝒟.disk x 1 then
    rdInv (A.neckQ h.choose) (𝒟.preGlue a.toPlumbing β A.neckQ u p)
      (ζ.2 h.choose (logE (𝒟.chart h.choose p)))
  else ζ.1 p

variable (𝒟 A β a) in
/-- **The section over `S_a`** along the glued map with the restriction `ζ.1` to the core and the
readings `ζ.2` on the necks. -/
def descSec (ζ : Section E X × (nodalPts X → ℝ × ℝ → E)) : 𝒟.Glued a.toPlumbing → E :=
  (𝒟.plumb a.toPlumbing).lift (𝒟.preSec A β a ζ)

section Desc

variable {ζ : Section E X × (nodalPts X → ℝ × ℝ → E)}

lemma preSec_of_mem (h0 : a.toPlumbing.at' x ≠ 0) (hp : p ∈ 𝒟.disk x 1) :
    𝒟.preSec A β a ζ p = rdInv (A.neckQ x) (𝒟.preGlue a.toPlumbing β A.neckQ u p)
      (ζ.2 x (logE (𝒟.chart x p))) := by
  have h : ∃ x, a.toPlumbing.at' x ≠ 0 ∧ p ∈ 𝒟.disk x 1 := ⟨x, h0, hp⟩
  have hx : h.choose = x := eq_of_mem (disk_subset_cdisk _ _ h.choose_spec.2)
    (disk_subset_cdisk _ _ hp)
  rw [preSec, dif_pos h, hx]

variable (h : 𝒟.IsGluingData A) (hβ : IsCutoff β) (hζ : A.IsGluedSection a.1 ζ)

include h hβ hζ in
lemma preSec_rel (p q : X.S) (hr : (𝒟.plumb a.toPlumbing).rel p q) :
    𝒟.preSec A β a ζ p = 𝒟.preSec A β a ζ q := by
  obtain ⟨x, hr⟩ := hr
  have hr' := hr.symm
  rw [preSec_of_mem hr.1 hr.2.1, preSec_of_mem hr'.1 hr'.2.1, neckQ_partner,
    preGlue_relAt hβ h.glueCharts hr, hζ.neck_eq (at_ne_zero_iff.1 hr.1) hr.logE_pos.le
      hr'.logE_pos.le (by rw [← at_eq_expPolar hr.1]; exact hr.2.2.2)]

include h hβ hζ in
lemma descSec_proj (hp : p ∈ 𝒟.dom a.toPlumbing) :
    𝒟.descSec A β a ζ (𝒟.proj a.toPlumbing p) = 𝒟.preSec A β a ζ p :=
  GluingRel.lift_proj (G := 𝒟.plumb a.toPlumbing) (preSec_rel h hβ hζ) hp

include h hβ hζ in
/-- The section on the core. -/
lemma descSec_core (hp : p ∈ A.glueCore a.1) :
    𝒟.descSec A β a ζ (𝒟.proj a.toPlumbing p) = ζ.1 p := by
  rw [descSec_proj h hβ hζ (mem_dom_of_core h hp), preSec, dif_neg]
  rintro ⟨x, h0, hx⟩; exact (HolAtlas.mem_glueCore_iff_disk h).1 hp x h0 hx

include h hβ hζ in
/-- The readings of the section on the necks. -/
lemma rd_descSec (h0 : a.toPlumbing.at' x ≠ 0) (hd : p ∈ 𝒟.dom a.toPlumbing)
    (hp : p ∈ 𝒟.disk x 1) :
    rd (A.neckQ x) (𝒟.gluedMap a.toPlumbing β A.neckQ u (𝒟.proj a.toPlumbing p))
      (𝒟.descSec A β a ζ (𝒟.proj a.toPlumbing p)) = ζ.2 x (logE (𝒟.chart x p)) := by
  rw [descSec_proj h hβ hζ hd, gluedMap_proj hβ h.glueCharts hd, preSec_of_mem h0 hp,
    rd_rdInv (A.neckQ_mem x) (preGlue_mem_source h h0 hp)]

include h hβ hζ in
/-- Off the middle parts of the necks the section is the one along `u` over `S°`. -/
lemma descSec_near (hd : p ∈ 𝒟.dom a.toPlumbing)
    (hn : ∀ x, a.toPlumbing.at' x ≠ 0 → p ∈ 𝒟.disk x 1 →
      (logE (𝒟.chart x p)).1 ≤ HolAtlas.lenAt a.1 x / 2 - 1) :
    𝒟.descSec A β a ζ (𝒟.proj a.toPlumbing p) = A.liftSec a.1 ζ p := by
  rcases core_or_disk (a := a) h p with hz | ⟨x, h0, hx⟩
  · rw [descSec_core h hβ hζ hz, HolAtlas.liftSec_core _ hz]
  · rw [descSec_proj h hβ hζ hd, preSec_of_mem h0 hx, HolAtlas.liftSec_of_mem h.disjointNecks ζ
      (at_ne_zero_iff.1 h0) (by rwa [h.openDisc_eq]), h.neck, ← gluedMap_proj hβ h.glueCharts hd,
      gluedMap_near h hβ hd hn]

include h hβ hζ in
/-- **The class of the section over `S_a`** at a point is the one of the section along `u` over
`S°`. -/
theorem secClassAt_descSec_iff (hκ : 𝒟.AgreesOn κ) (hk : 3 ≤ k) (hu : MapClass (E := E) k δ u)
    (hp : p ∈ 𝒟.dom a.toPlumbing) :
    SecClassAt (X := 𝒟.glue a κ hκ) (𝒟.gluedMap a.toPlumbing β A.neckQ u) k δ
      (𝒟.descSec A β a ζ) (𝒟.proj a.toPlumbing p) ↔ SecClassAt u k δ (A.liftSec a.1 ζ) p := by
  rcases core_or_disk (a := a) h p with hz | ⟨x, h0, hx⟩
  · rw [secClassAt_proj_iff hκ hp]
    have hn := eventually_near hp ((HolAtlas.mem_glueCore_iff_disk h).1 hz)
    have e1 : (fun p => 𝒟.gluedMap a.toPlumbing β A.neckQ u (𝒟.proj a.toPlumbing p)) =ᶠ[𝓝 p] u :=
      hn.mono fun q hq => gluedMap_near h hβ hq.1 hq.2
    have e2 : (fun p => 𝒟.descSec A β a ζ (𝒟.proj a.toPlumbing p)) =ᶠ[𝓝 p] A.liftSec a.1 ζ :=
      hn.mono fun q hq => descSec_near h hβ hζ hq.1 hq.2
    exact ⟨secClassAt_congr_both e1 e2, secClassAt_congr_both e1.symm e2.symm⟩
  · have hw := mapClass_gluedMap (κ := κ) hκ hβ h.glueCharts (longNecks_toPlumbing a) hk hu
    have hs := gluedMap_mem_source h hβ h0 hp hx
    have hxo : p ∈ A.openDisc x := by rwa [h.openDisc_eq]
    have hs' := A.neck_image x p hxo.1
    have e : (fun p => rd (A.neckQ x) (𝒟.gluedMap a.toPlumbing β A.neckQ u (𝒟.proj a.toPlumbing p))
        (𝒟.descSec A β a ζ (𝒟.proj a.toPlumbing p))) =ᶠ[𝓝 p]
          fun p => rd (A.neckQ x) (u p) (A.liftSec a.1 ζ p) := by
      filter_upwards [isOpen_dom.mem_nhds hp, (isOpen_disk x 1).mem_nhds hx] with q h1 h2
      rw [rd_descSec h hβ hζ h0 h1 h2, HolAtlas.rd_liftSec h.disjointNecks ζ (at_ne_zero_iff.1 h0)
        (by rwa [h.openDisc_eq]), h.neck]
    constructor
    · intro hc
      exact ⟨A.neckQ x, A.neckQ_mem x, hs',
        ((ptClass_proj_iff hκ hp).1 (hc.read hk hw (A.neckQ_mem x) hs)).congr e⟩
    · intro hc
      exact ⟨A.neckQ x, A.neckQ_mem x, hs,
        (ptClass_proj_iff hκ hp).2 ((hc.read hk hu (A.neckQ_mem x) hs').congr e.symm)⟩

include h hβ hζ in
/-- **The classes correspond**: the section over `S_a` is of class `H^k_loc` off the remaining nodal
points and `(k, δ)` at them if and only if its description is. -/
theorem secClass_descSec_iff (hκ : 𝒟.AgreesOn κ) (hk : 3 ≤ k) (hu : MapClass (E := E) k δ u) :
    SecClass (X := 𝒟.glue a κ hκ) k δ (𝒟.gluedMap a.toPlumbing β A.neckQ u)
      (𝒟.descSec A β a ζ) ↔ A.GluedSecClass 𝒟 a k δ ζ := by
  constructor
  · exact fun hc p hp => (secClassAt_descSec_iff h hβ hζ hκ hk hu hp).1 (hc _)
  · intro hc z
    obtain ⟨p, hp, rfl⟩ := GluingRel.exists_rep (G := 𝒟.plumb a.toPlumbing) z
    exact (secClassAt_descSec_iff h hβ hζ hκ hk hu hp).2 (hc p hp)

include h hβ hζ in
/-- **The section over `S_a` is continuous.** -/
theorem isContSection_descSec (hκ : 𝒟.AgreesOn κ) (hu : Continuous u) :
    IsContSection (X := 𝒟.glue a κ hκ) (𝒟.gluedMap a.toPlumbing β A.neckQ u)
      (𝒟.descSec A β a ζ) := by
  refine HolAtlas.isContSection_of_rd (X := 𝒟.glue a κ hκ) (continuous_gluedMap_of h hβ hu)
    fun z => ?_
  obtain ⟨p, hp, rfl⟩ := GluingRel.exists_rep (G := 𝒟.plumb a.toPlumbing) z
  rcases core_or_disk (a := a) h p with hz | ⟨x, h0, hx⟩
  · have hn := eventually_near hp ((HolAtlas.mem_glueCore_iff_disk h).1 hz)
    have e1 := gluedMap_near (β := β) h hβ hp hn.self_of_nhds.2
    refine ⟨chartAt E (u p), HolAtlas.chartAt_mem _, ?_, ?_⟩
    · change 𝒟.gluedMap a.toPlumbing β A.neckQ u (𝒟.proj a.toPlumbing p) ∈ _
      rw [e1]; exact mem_chart_source E _
    · refine (GluingRel.continuousAt_iff_comp_proj (G := 𝒟.plumb a.toPlumbing) hp).2 ?_
      have h1 := HolAtlas.isContSection_unglueSec (β := β) h.disjointNecks a.2 hβ hζ hu
      refine (h1.continuousAt_rd hu (HolAtlas.chartAt_mem (u p)) (mem_chart_source E _)).congr ?_
      filter_upwards [hn] with q hq
      change _ = rd _ (𝒟.gluedMap a.toPlumbing β A.neckQ u (𝒟.proj a.toPlumbing q))
        (𝒟.descSec A β a ζ (𝒟.proj a.toPlumbing q))
      rw [gluedMap_near h hβ hq.1 hq.2, descSec_near h hβ hζ hq.1 hq.2]
      conv_rhs => rw [← HolAtlas.totalGlue_unglueSec h.disjointNecks a.2 hβ hζ]
      rw [HolAtlas.liftSec_totalGlue_near h hβ hq.1 hq.2]
  · have hr := relAt_of_mem_dom hp h0 hx
    refine ⟨A.neckQ x, A.neckQ_mem x, gluedMap_mem_source h hβ h0 hp hx, ?_⟩
    refine (GluingRel.continuousAt_iff_comp_proj (G := 𝒟.plumb a.toPlumbing) hp).2 ?_
    have h1 : ContinuousAt (fun w => ζ.2 x (logE w)) (𝒟.chart x p) :=
      continuousAt_comp_logE (hζ.periodic x) hr.chart_ne_zero fun t =>
        (hζ.neck_cont x (at_ne_zero_iff.1 h0)).continuousAt
          (prod_mem_nhds (Icc_mem_nhds hr.logE_pos hr.logE_lt) univ_mem)
    refine (ContinuousAt.comp (g := fun w => ζ.2 x (logE w)) h1
      ((𝒟.chart x).continuousAt hx.1)).congr ?_
    filter_upwards [isOpen_dom.mem_nhds hp, (isOpen_disk x 1).mem_nhds hx] with q h1 h2
    exact (rd_descSec h hβ hζ h0 h1 h2).symm

include h hβ hζ in
/-- **Equal values at the remaining nodal pairs.** -/
theorem isMatchingSection_descSec (hκ : 𝒟.AgreesOn κ) :
    IsMatchingSection (𝒟.glue a κ hκ) (𝒟.descSec A β a ζ) := by
  have hc : ∀ x : nodalPts X, a.toPlumbing.at' x = 0 → x.1 ∈ A.glueCore a.1 := fun x h0 =>
    (HolAtlas.mem_glueCore_iff_disk h).2 fun y hy hx => hy (by
      obtain rfl := eq_of_nodal_mem (disk_subset_cdisk _ _ hx); exact h0)
  rintro z w ⟨x, h0, he⟩
  have h0' : a.toPlumbing.at' (partner x) = 0 := by rwa [a.toPlumbing.at_partner]
  have h1 := hζ.nodal x (a.toPlumbing_at_eq_zero.1 h0)
  rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [descSec_core h hβ hζ (hc x h0), descSec_core h hβ hζ (hc _ h0'), h1]
  · rw [descSec_core h hβ hζ (hc x h0), descSec_core h hβ hζ (hc _ h0'), h1]

end Desc

/-! ## 4. The restrictions of a section over `S_a` -/

variable (𝒟 A β a) in
open Classical in
/-- **The restriction to the core and the readings on the necks** of a section over `S_a` along the
glued map. -/
def readSec : (𝒟.Glued a.toPlumbing → E) →ₗ[ℝ] Section E X × (nodalPts X → ℝ × ℝ → E) where
  toFun Z := (fun z => if z ∈ A.glueCore a.1 then Z (𝒟.proj a.toPlumbing z) else 0,
    fun x p => if a.1 (nodeOf x) ≠ 0 ∧ p.1 ∈ Icc 0 (HolAtlas.lenAt a.1 x) then
      rd (A.neckQ x) (𝒟.gluedMap a.toPlumbing β A.neckQ u (𝒟.neckMap a.toPlumbing x (expPolar p)))
        (Z (𝒟.neckMap a.toPlumbing x (expPolar p))) else 0)
  map_add' Z Z' := by
    refine Prod.ext (funext fun z => ?_) (funext fun x => funext fun p => ?_)
    · simp only [Prod.fst_add, Pi.add_apply]; split_ifs <;> simp
    · simp only [Prod.snd_add, Pi.add_apply]; split_ifs <;> simp
  map_smul' c Z := by
    refine Prod.ext (funext fun z => ?_) (funext fun x => funext fun p => ?_)
    · simp only [Prod.smul_fst, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp
    · simp only [Prod.smul_snd, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

section Read

variable {Z : 𝒟.Glued a.toPlumbing → E}

lemma readSec_core {z : X.S} (hz : z ∈ A.glueCore a.1) :
    (𝒟.readSec A β a Z).1 z = Z (𝒟.proj a.toPlumbing z) := if_pos hz

lemma readSec_neck (h0 : a.1 (nodeOf x) ≠ 0) {p : ℝ × ℝ}
    (hp : p.1 ∈ Icc 0 (HolAtlas.lenAt a.1 x)) : (𝒟.readSec A β a Z).2 x p =
      rd (A.neckQ x) (𝒟.gluedMap a.toPlumbing β A.neckQ u (𝒟.neckMap a.toPlumbing x (expPolar p)))
        (Z (𝒟.neckMap a.toPlumbing x (expPolar p))) := if_pos ⟨h0, hp⟩

/-- The annulus of a neck in polar coordinates. -/
lemma norm_expPolar_mem (h0 : a.1 (nodeOf x) ≠ 0) {p : ℝ × ℝ}
    (hp : p.1 ∈ Icc 0 (HolAtlas.lenAt a.1 x)) :
    ‖a.toPlumbing.at' x‖ ≤ ‖expPolar p‖ ∧ ‖expPolar p‖ ≤ 1 := by
  rw [at_eq_expPolar (at_ne_zero_iff.2 h0)]
  refine ⟨norm_expPolar_le_iff.2 hp.2, norm_expPolar_le_one_iff.2 hp.1⟩

/-- The reflected point of a neck. -/
lemma neckMap_reflect (h0 : a.1 (nodeOf x) ≠ 0) {p : ℝ × ℝ}
    (hp : p.1 ∈ Icc 0 (HolAtlas.lenAt a.1 x)) :
    𝒟.neckMap a.toPlumbing (partner x) (expPolar (HolAtlas.lenAt a.1 x - p.1,
      glTwist (a.1 (nodeOf x)) - p.2)) = 𝒟.neckMap a.toPlumbing x (expPolar p) := by
  have h1 := norm_expPolar_mem h0 hp
  rw [← neckMap_partner (at_ne_zero_iff.2 h0) h1.1 h1.2, at_eq_expPolar (at_ne_zero_iff.2 h0)]
  congr 1
  rw [eq_div_iff (expPolar_ne_zero _), ← expPolar_add]
  congr 1; ext <;> simp

lemma readSec_symm (Z : 𝒟.Glued a.toPlumbing → E) (h0 : a.1 (nodeOf x) ≠ 0) {p : ℝ × ℝ}
    (hp : p.1 ∈ Icc 0 (HolAtlas.lenAt a.1 x)) :
    (𝒟.readSec A β a Z).2 (partner x) (HolAtlas.lenAt a.1 x - p.1,
      glTwist (a.1 (nodeOf x)) - p.2) = (𝒟.readSec A β a Z).2 x p := by
  rw [readSec_neck h0 hp, readSec_neck (by rwa [nodeOf_partner]) (by
    rw [HolAtlas.lenAt_partner]; exact ⟨sub_nonneg.2 hp.2, sub_le_self _ hp.1⟩),
    neckMap_reflect h0 hp, neckQ_partner]

variable (h : 𝒟.IsGluingData A) (hβ : IsCutoff β)

include h hβ in
/-- The points of the boundary circle of a neck. -/
lemma neckMap_zero (h0 : a.1 (nodeOf x) ≠ 0) (t : ℝ) :
    𝒟.neckMap a.toPlumbing x (expPolar (0, t)) = 𝒟.proj a.toPlumbing (A.neckPt x (0, t)) ∧
      A.neckPt x (0, t) ∈ A.glueCore a.1 ∧
      𝒟.gluedMap a.toPlumbing β A.neckQ u (𝒟.proj a.toPlumbing (A.neckPt x (0, t))) =
        u (A.neckPt x (0, t)) := by
  have hc := HolAtlas.neckPt_zero_mem_glueCore h.disjointNecks (a := a.1) x t
  refine ⟨?_, hc, gluedMap_core hβ h.glueCharts ((HolAtlas.mem_glueCore_iff_disk h).1 hc)⟩
  have h1 : ‖expPolar (0, t)‖ = 1 := by rw [norm_expPolar]; simp
  rw [neckMap_of_lt (by rw [h1]; exact a.toPlumbing.norm_lt x), h.neckPt_eq]

include h hβ in
/-- **The restrictions of a continuous section** over `S_a` with equal values at the remaining nodal
pairs. -/
theorem isGluedSection_readSec (hκ : 𝒟.AgreesOn κ) (hu : Continuous u)
    (hZ : IsContSection (X := 𝒟.glue a κ hκ) (𝒟.gluedMap a.toPlumbing β A.neckQ u) Z)
    (hZm : IsMatchingSection (𝒟.glue a κ hκ) Z) :
    A.IsGluedSection a.1 (𝒟.readSec A β a Z) where
  core_cont z hz ψ hψ hs := by
    have hd := mem_dom_of_core h hz
    have hn := eventually_near hd ((HolAtlas.mem_glueCore_iff_disk h).1 hz)
    have hw := continuous_gluedMap_of (a := a) h hβ hu
    have e1 := gluedMap_near (β := β) h hβ hd hn.self_of_nhds.2
    have h1 := IsContSection.continuousAt_rd (X := 𝒟.glue a κ hκ) hw hZ hψ
      (y := 𝒟.proj a.toPlumbing z) (by
        change 𝒟.gluedMap a.toPlumbing β A.neckQ u (𝒟.proj a.toPlumbing z) ∈ _; rwa [e1])
    have h2 := (GluingRel.continuousAt_iff_comp_proj (G := 𝒟.plumb a.toPlumbing) hd).1 h1
    have h3 : ContinuousAt (fun y => rd ψ (u y) (Z (𝒟.proj a.toPlumbing y))) z := by
      refine h2.congr ?_
      filter_upwards [hn] with y hy
      change rd ψ (𝒟.gluedMap a.toPlumbing β A.neckQ u (𝒟.proj a.toPlumbing y)) _ = _
      rw [gluedMap_near h hβ hy.1 hy.2]
    exact h3.continuousWithinAt.congr (fun y hy => by rw [readSec_core hy])
      (by rw [readSec_core hz])
  nodal x h0 := by
    have h0' := a.toPlumbing_at_eq_zero.2 h0
    have hc : ∀ x : nodalPts X, a.toPlumbing.at' x = 0 → x.1 ∈ A.glueCore a.1 := fun x h0 =>
      (HolAtlas.mem_glueCore_iff_disk h).2 fun y hy hx => hy (by
        obtain rfl := eq_of_nodal_mem (disk_subset_cdisk _ _ hx); exact h0)
    rw [readSec_core (hc x h0'), readSec_core (hc _ (by rwa [a.toPlumbing.at_partner]))]
    exact hZm _ _ ⟨x, h0', rfl⟩
  periodic x s t := by
    by_cases h' : a.1 (nodeOf x) ≠ 0 ∧ s ∈ Icc 0 (HolAtlas.lenAt a.1 x)
    · rw [readSec_neck h'.1 (p := (s, t + 1)) h'.2, readSec_neck h'.1 (p := (s, t)) h'.2,
        expPolar_add_one]
    · exact (if_neg h').trans (if_neg h').symm
  neck_cont x h0 := by
    have h0' := at_ne_zero_iff.2 h0
    refine ContinuousOn.congr (f := fun p => rd (A.neckQ x)
      (𝒟.gluedMap a.toPlumbing β A.neckQ u (𝒟.neckMap a.toPlumbing x (expPolar p)))
        (Z (𝒟.neckMap a.toPlumbing x (expPolar p)))) ?_ fun p hp => readSec_neck h0 hp.1
    rintro p ⟨hp, -⟩
    have h1 := norm_expPolar_mem h0 hp
    refine ContinuousAt.continuousWithinAt (ContinuousAt.comp
      (g := fun z => rd (A.neckQ x) (𝒟.gluedMap a.toPlumbing β A.neckQ u z) (Z z))
      (f := fun p => 𝒟.neckMap a.toPlumbing x (expPolar p)) ?_
      (ContinuousAt.comp (g := 𝒟.neckMap a.toPlumbing x)
        (contMDiffAt_neckMap h0' h1.1 h1.2).continuousAt
          contDiff_polarCoord.continuous.continuousAt))
    refine IsContSection.continuousAt_rd (X := 𝒟.glue a κ hκ)
      (continuous_gluedMap_of h hβ hu) hZ (A.neckQ_mem x) ?_
    -- the glued map takes the closed neck into the domain of the chart
    have key : ∀ (y : nodalPts X) (q : ℝ × ℝ), a.1 (nodeOf y) ≠ 0 → 0 ≤ q.1 →
        q.1 < HolAtlas.lenAt a.1 y → 𝒟.gluedMap a.toPlumbing β A.neckQ u
          (𝒟.neckMap a.toPlumbing y (expPolar q)) ∈ (A.neckQ y).source := by
      intro y q hy hq0 hq1
      have hy' := at_ne_zero_iff.2 hy
      rcases hq0.eq_or_lt with hq | hq
      · obtain ⟨h2, h3, h4⟩ := neckMap_zero (β := β) h hβ hy q.2
        have e : q = (0, q.2) := Prod.ext hq.symm rfl
        rw [e, h2, h4]; exact A.neck_image y _ (A.neckPt_mem le_rfl)
      · have h2 : ‖a.toPlumbing.at' y‖ < ‖expPolar q‖ := by
          rw [at_eq_expPolar hy']; exact norm_expPolar_lt_iff.2 hq1
        have h3 : ‖expPolar q‖ < 1 := by
          rw [norm_expPolar, Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]
        rw [neckMap_of_lt h2]
        exact gluedMap_mem_source h hβ hy' (pt_mem_dom h2 h3.le) (pt_mem_disk h3.le h3)
    rcases hp.2.lt_or_eq with h2 | h2
    · exact key x p h0 hp.1 h2
    · have h3 := key (partner x) (HolAtlas.lenAt a.1 x - p.1, glTwist (a.1 (nodeOf x)) - p.2)
        (by rwa [nodeOf_partner]) (sub_nonneg.2 hp.2) (by
          rw [HolAtlas.lenAt_partner]
          have := HolAtlas.four_lt_lenAt a.2 h0
          simp only; linarith)
      rwa [neckMap_reflect h0 hp, neckQ_partner] at h3
  symm x h0 p hp := readSec_symm Z h0 hp
  boundary x h0 t := by
    have hR := HolAtlas.four_lt_lenAt a.2 h0
    obtain ⟨h1, h2, h3⟩ := neckMap_zero (β := β) h hβ h0 t
    rw [readSec_neck h0 (p := (0, t)) ⟨le_rfl, by linarith⟩, h1, h3, HolAtlas.nv, readSec_core h2]
  core_supp z hz := if_neg hz
  neck_supp x p hp := if_neg hp

include h hβ in
/-- **A section over `S_a` is determined by its restrictions.** -/
theorem descSec_readSec (hκ : 𝒟.AgreesOn κ) (hu : Continuous u)
    (hZ : IsContSection (X := 𝒟.glue a κ hκ) (𝒟.gluedMap a.toPlumbing β A.neckQ u) Z)
    (hZm : IsMatchingSection (𝒟.glue a κ hκ) Z) :
    𝒟.descSec A β a (𝒟.readSec A β a Z) = Z := by
  have hζ := isGluedSection_readSec h hβ hκ hu hZ hZm
  funext z
  obtain ⟨p, hp, rfl⟩ := GluingRel.exists_rep (G := 𝒟.plumb a.toPlumbing) z
  change 𝒟.descSec A β a _ (𝒟.proj a.toPlumbing p) = Z (𝒟.proj a.toPlumbing p)
  rcases core_or_disk (a := a) h p with hz | ⟨x, h0, hx⟩
  · rw [descSec_core h hβ hζ hz, readSec_core hz]
  · have hr := relAt_of_mem_dom hp h0 hx
    refine HolAtlas.rd_injective (A.neckQ_mem x) (gluedMap_mem_source h hβ h0 hp hx) ?_
    have e : 𝒟.neckMap a.toPlumbing x (expPolar (logE (𝒟.chart x p))) =
        𝒟.proj a.toPlumbing p := by
      rw [expPolar_logE hr.chart_ne_zero, neckMap_of_lt hr.lt_norm, pt_chart hx.1]
    rw [rd_descSec h hβ hζ h0 hp hx, readSec_neck (at_ne_zero_iff.1 h0) hr.logE_mem, e]

include h hβ in
/-- **The restrictions of the section with given restrictions.** -/
theorem readSec_descSec {ζ : Section E X × (nodalPts X → ℝ × ℝ → E)}
    (hζ : A.IsGluedSection a.1 ζ) : 𝒟.readSec A β a (𝒟.descSec A β a ζ) = ζ := by
  refine Prod.ext (funext fun z => ?_) (funext fun x => funext fun p => ?_)
  · by_cases hz : z ∈ A.glueCore a.1
    · rw [readSec_core hz, descSec_core h hβ hζ hz]
    · rw [hζ.core_supp z hz]; exact if_neg hz
  by_cases hp : a.1 (nodeOf x) ≠ 0 ∧ p.1 ∈ Icc 0 (HolAtlas.lenAt a.1 x)
  · obtain ⟨h0, hp⟩ := hp
    have key : ∀ (y : nodalPts X) (q : ℝ × ℝ), a.1 (nodeOf y) ≠ 0 → 0 ≤ q.1 →
        q.1 < HolAtlas.lenAt a.1 y →
          (𝒟.readSec A β a (𝒟.descSec A β a ζ)).2 y q = ζ.2 y q := by
      intro y q hy hq0 hq1
      have hy' := at_ne_zero_iff.2 hy
      rcases hq0.eq_or_lt with hq | hq
      · obtain ⟨h2, h3, h4⟩ := neckMap_zero (β := β) h hβ hy q.2
        have e : q = (0, q.2) := Prod.ext hq.symm rfl
        rw [e, readSec_neck hy (p := (0, q.2)) ⟨le_rfl, by simp only; linarith⟩, h2, h4,
          descSec_core h hβ hζ h3, hζ.boundary y hy]
        rfl
      · have h2 : ‖a.toPlumbing.at' y‖ < ‖expPolar q‖ := by
          rw [at_eq_expPolar hy']; exact norm_expPolar_lt_iff.2 hq1
        have h3 : ‖expPolar q‖ < 1 := by
          rw [norm_expPolar, Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]
        rw [readSec_neck hy ⟨hq0, hq1.le⟩, neckMap_of_lt h2,
          rd_descSec h hβ hζ hy' (pt_mem_dom h2 h3.le) (pt_mem_disk h3.le h3), chart_pt h3.le,
          comp_logE_expPolar (hζ.periodic y)]
    rcases hp.2.lt_or_eq with h2 | h2
    · exact key x p h0 hp.1 h2
    · rw [← readSec_symm _ h0 hp, ← hζ.symm x h0 p hp]
      refine key (partner x) _ (by rwa [nodeOf_partner]) (sub_nonneg.2 hp.2) ?_
      rw [HolAtlas.lenAt_partner]
      have := HolAtlas.four_lt_lenAt a.2 h0
      simp only; linarith
  · rw [hζ.neck_supp x p hp]; exact if_neg hp

/-- **The sections over the noded surface `S_a` along the glued map**, continuous and with equal
values at the remaining nodal pairs, are the pairs of a section over the core and of readings on the
necks which fit together. -/
def gluedSectionsEquiv (hκ : 𝒟.AgreesOn κ) (hu : Continuous u) :
    contSections (E := E) (𝒟.glue a κ hκ) (𝒟.gluedMap a.toPlumbing β A.neckQ u) ≃ₗ[ℝ]
      A.gluedSections a.1 where
  toFun Z := ⟨𝒟.readSec A β a Z.1, isGluedSection_readSec h hβ hκ hu Z.2.1 Z.2.2⟩
  map_add' Z Z' := Subtype.ext (map_add (𝒟.readSec A β a) Z.1 Z'.1)
  map_smul' c Z := Subtype.ext (map_smul (𝒟.readSec A β a) c Z.1)
  invFun ζ := ⟨𝒟.descSec A β a ζ.1, isContSection_descSec h hβ ζ.2 hκ hu,
    isMatchingSection_descSec h hβ ζ.2 hκ⟩
  left_inv Z := Subtype.ext (descSec_readSec h hβ hκ hu Z.2.1 Z.2.2)
  right_inv ζ := Subtype.ext (readSec_descSec h hβ ζ.2)

end Read

/-! ## 5. The gluing onto the sections over `S_a` -/

section Glue

variable {σ : ℝ} {T : Set X.S} (h : 𝒟.IsGluingData A) (hβ : IsCutoff β) (hD : A.DeepNecks σ T)
  (hs : HolAtlas.SmallFor σ a.1) (hκ : 𝒟.AgreesOn κ)

variable (𝒟 A β a) in
/-- **The glued section** `⊕_a η : S_a → (⊕_a u)^*TQ`. -/
def glueSection (η : Section E X) : 𝒟.Glued a.toPlumbing → E :=
  𝒟.descSec A β a (A.totalGlue β a.1 η)

/-- **The gluing `⊕_a` as a linear bijection** from the continuous sections `η` along `u` with equal
values at the nodal pairs and `π_a η = η` onto the continuous sections along the glued map over the
noded surface `S_a` with equal values at the remaining nodal pairs. -/
def glueSectionEquiv (hu : Continuous u) (hun : ∀ x y, s(x, y) ∈ X.nodes → u x = u y) :
    HolAtlas.fixedSections hD hs hβ hu ≃ₗ[ℝ]
      contSections (E := E) (𝒟.glue a κ hκ) (𝒟.gluedMap a.toPlumbing β A.neckQ u) :=
  (HolAtlas.totalGlueEquiv h.disjointNecks hD hs hβ hu hun).trans
    (gluedSectionsEquiv h hβ hκ hu).symm

lemma glueSectionEquiv_apply (hu : Continuous u) (hun : ∀ x y, s(x, y) ∈ X.nodes → u x = u y)
    (η : HolAtlas.fixedSections hD hs hβ hu) :
    ((glueSectionEquiv h hβ hD hs hκ hu hun η : contSections (E := E) (𝒟.glue a κ hκ)
      (𝒟.gluedMap a.toPlumbing β A.neckQ u)) : 𝒟.Glued a.toPlumbing → E) =
        𝒟.glueSection A β a η.1 := rfl

variable {η : Section E X}

include h hβ in
/-- **On the core**, in particular at the marked points and at the points of the stabilization, the
glued section is `η`. -/
theorem glueSection_core (hu : Continuous u) (hη : IsContSection u η)
    (hm : IsMatchingSection X η) (hp : p ∈ A.glueCore a.1) :
    𝒟.glueSection A β a η (𝒟.proj a.toPlumbing p) = η p := by
  rw [glueSection, descSec_core h hβ
    (HolAtlas.isGluedSection_totalGlue hβ h.disjointNecks a.2 hu hη hm) hp,
    HolAtlas.totalGlue_core hp]

include h hβ in
/-- **On a neck** the glued section is `β η(p) + (1 - β) η(q)` at the point given by the identified
points `p`, `q`, read in the chart of `Q` at the nodal value. -/
theorem glueSection_neck (hu : Continuous u) (hη : IsContSection u η)
    (hm : IsMatchingSection X η) (hr : 𝒟.RelAt a.toPlumbing x p q) :
    rd (A.neckQ x) (𝒟.gluedMap a.toPlumbing β A.neckQ u (𝒟.proj a.toPlumbing p))
      (𝒟.glueSection A β a η (𝒟.proj a.toPlumbing p)) =
        weight β (a.toPlumbing.at' x) (𝒟.chart x p) • rd (A.neckQ x) (u p) (η p) +
          (1 - weight β (a.toPlumbing.at' x) (𝒟.chart x p)) • rd (A.neckQ x) (u q) (η q) := by
  rw [glueSection, rd_descSec h hβ (HolAtlas.isGluedSection_totalGlue hβ h.disjointNecks a.2 hu hη
    hm) hr.1 hr.mem_dom hr.2.1, hr.totalGlue_read h]

include h hβ hD hs in
/-- **The levels**: for `π_a η = η` the glued section is of class `H^k_loc` off the remaining nodal
points of `S_a` and of class `(k, δ)` at them if and only if `η` is of class `(k, δ)`. -/
theorem secClass_glueSection_iff (hk : 3 ≤ k) (hδ : 0 ≤ δ) (hu : MapClass (E := E) k δ u)
    (hη : η ∈ HolAtlas.fixedSections hD hs hβ hu.continuous) :
    SecClass (X := 𝒟.glue a κ hκ) k δ (𝒟.gluedMap a.toPlumbing β A.neckQ u)
      (𝒟.glueSection A β a η) ↔ SecClass k δ u η := by
  rw [glueSection, secClass_descSec_iff h hβ (HolAtlas.isGluedSection_totalGlue hβ h.disjointNecks
    a.2 hu.continuous hη.1 hη.2.1) hκ hk hu, ← HolAtlas.secClass_iff_glued h hβ hD hs hk hδ hu hη]

end Glue

end SmallDiskStructure

end GWMemoir.General
