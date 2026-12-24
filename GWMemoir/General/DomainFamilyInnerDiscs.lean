import GWMemoir.General.DomainFamilyFreezing
import GWMemoir.General.BubbleTreeShrink

/-!
# Smaller discs with smaller coordinate domains

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, pp. 13–20.

A structure `k` which agrees with `j` on the closed discs `|z_x| ≤ 1` agrees with `j` on the domains of the
coordinates `l z_x`, `l ≥ 2`, restricted to the open discs `|z_x| < 1`.  Gluing with these coordinates and
the parameters `l² c` gives the same surfaces.

## Main results

* `inner 𝒟 l`: the smaller discs; `inner_std`: `k = j` on the domains of their coordinates.
* `innerPar l c`: the parameters `l² c`.
* `innerMap`: the maps from the surfaces glued with the smaller discs; **`exists_innerIso`**, `innerMap_proj`,
  **`coreSmoothAt_innerMap`**, `innerInv`, **`coreSmoothAt_innerInv`**.
* **`FrozenBase.ofIso`**: the frozen surface `Y ≅ (S_{c₀}, k₀)`, with the smaller discs.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

open SmallDiskStructure

variable {m : ℕ} {X Y : NodalSurface m} (𝒟 : SmallDiskStructure X) (l : SphereScale)
  {c : PlumbingPar X} {p s : X.S} {x : nodalPts X} {k : AlmostComplexStructure E2 X.S}

lemma shrink_cdisk_subset (x : nodalPts X) : (shrinkDisks 𝒟 l).cdisk x 1 ⊆ 𝒟.disk x 1 := fun p hp => by
  rw [mem_shrink_cdisk] at hp
  exact ⟨hp.1, by nlinarith [norm_nonneg (𝒟.chart x p), l.2, hp.2]⟩

/-- **The smaller discs `|z_x| ≤ 1/l`**, with coordinates defined on the open discs `|z_x| < 1`. -/
def inner : SmallDiskStructure X :=
  (shrinkDisks 𝒟 l).restrict (fun x => 𝒟.disk x 1) (fun x => isOpen_disk x 1) (shrink_cdisk_subset 𝒟 l)

variable {𝒟 l}

lemma inner_source_subset : ((inner 𝒟 l).chart x).source ⊆ 𝒟.disk x 1 := fun p hp => by
  rw [inner, restrict_source] at hp; exact hp.2

lemma inner_cdisk {r : ℝ} (hr : r ≤ 1) : (inner 𝒟 l).cdisk x r = (shrinkDisks 𝒟 l).cdisk x r := restrict_cdisk x hr

lemma inner_cdisk_subset (x : nodalPts X) : (inner 𝒟 l).cdisk x 1 ⊆ 𝒟.disk x 1 := by
  rw [inner_cdisk le_rfl]; exact shrink_cdisk_subset 𝒟 l x

lemma inner_chart (p : X.S) : (inner 𝒟 l).chart x p = l.1 * 𝒟.chart x p := rfl

lemma inner_disk : (inner 𝒟 l).disk x 1 = (shrinkDisks 𝒟 l).disk x 1 := by
  ext p
  constructor
  · intro h
    have h1 := disk_subset_cdisk x 1 h
    rw [inner_cdisk le_rfl] at h1
    exact ⟨h1.1, h.2⟩
  · intro h
    have h1 := disk_subset_cdisk x 1 h
    rw [← inner_cdisk le_rfl] at h1
    exact ⟨h1.1, h.2⟩

lemma inner_dom : (inner 𝒟 l).dom c = (shrinkDisks 𝒟 l).dom c := by
  ext p
  refine forall_congr' fun x => ?_
  rw [inner_cdisk (c.norm_lt x).le]

lemma inner_relAt : (inner 𝒟 l).RelAt c x p s ↔ (shrinkDisks 𝒟 l).RelAt c x p s := by
  change (_ ∧ p ∈ (inner 𝒟 l).disk x 1 ∧ s ∈ (inner 𝒟 l).disk (partner x) 1 ∧ _) ↔ (_ ∧ _ ∧ _ ∧ _)
  rw [inner_disk, inner_disk]; rfl

lemma inner_agreesOn (hk : 𝒟.AgreesOn k) : (inner 𝒟 l).AgreesOn k := fun x p hp =>
  hk x p (disk_subset_cdisk _ _ (inner_cdisk_subset x hp))

/-- The structures are standard on the domains of the coordinates. -/
lemma inner_std (hk : 𝒟.AgreesOn k) (x : nodalPts X) : ∀ p ∈ ((inner 𝒟 l).chart x).source, k.J p = X.j.J p :=
  fun p hp => hk x p (disk_subset_cdisk _ _ (inner_source_subset hp))

/-! ### The parameters -/

variable (l) in
/-- The parameters for which `l² |c_x| < 1`. -/
def IsShort (c : PlumbingPar X) : Prop := ∀ x, l.1 ^ 2 * ‖c.at' x‖ < 1

open Classical in
variable (l) in
/-- **The parameters `l² c`**. -/
def innerPar (c : PlumbingPar X) : PlumbingPar X := if h : IsShort l c then shrinkPar l c h else 0

lemma innerPar_of (h : IsShort l c) : innerPar l c = shrinkPar l c h := dif_pos h

lemma innerPar_val (h : IsShort l c) (e : X.nodes) : (innerPar l c).1 e = (l.1 : ℂ) ^ 2 * c.1 e := by
  rw [innerPar_of h]; rfl

lemma innerPar_at (h : IsShort l c) (x : nodalPts X) : (innerPar l c).at' x = (l.1 : ℂ) ^ 2 * c.at' x :=
  innerPar_val h _

lemma innerPar_eq_zero_iff (h : IsShort l c) (x : nodalPts X) : (innerPar l c).at' x = 0 ↔ c.at' x = 0 := by
  rw [innerPar_of h]; exact shrinkPar_eq_zero_iff h x

lemma isOpen_isShort : IsOpen {c : PlumbingPar X | IsShort l c} := by
  have : {c : PlumbingPar X | IsShort l c} = ⋂ x : nodalPts X, {c | l.1 ^ 2 * ‖c.at' x‖ < 1} := by
    ext c; simp [IsShort]
  rw [this]
  exact isOpen_iInter_of_finite fun x => isOpen_lt (continuous_const.mul
    ((continuous_apply (nodeOf x)).comp continuous_subtype_val).norm) continuous_const

lemma isShort_zero : IsShort l (0 : PlumbingPar X) := fun x => by
  have : (0 : PlumbingPar X).at' x = 0 := rfl
  rw [this]; simp

lemma continuousAt_innerPar (h : IsShort l c) : ContinuousAt (innerPar l) c := by
  refine Topology.IsInducing.subtypeVal.continuousAt_iff.2 ?_
  have h1 : ContinuousAt (fun c : PlumbingPar X => fun e => (l.1 : ℂ) ^ 2 * c.1 e) c :=
    
    continuousAt_pi.2 fun e => ContinuousAt.mul continuousAt_const
      ((continuous_apply e).comp continuous_subtype_val).continuousAt
  refine h1.congr ?_
  filter_upwards [isOpen_isShort.mem_nhds h] with c' h' using funext fun e => (innerPar_val h' e).symm

/-- The parameters `l² c` are smooth where `c` is. -/
lemma smoothPar_innerPar {T W : Type*} [TopologicalSpace T] [NormedAddCommGroup W] [NormedSpace ℝ W] {θ : T → W}
    {c : T → PlumbingPar X} {t₀ : T} (hc : SmoothPar θ c t₀) (hct : ContinuousAt c t₀) (h : IsShort l (c t₀)) :
    SmoothPar θ (fun t => innerPar l (c t)) t₀ := by
  obtain ⟨C, h1, h2⟩ := hc
  refine ⟨fun w e => (l.1 : ℂ) ^ 2 * C w e, contDiffAt_pi.2 fun e => contDiffAt_const.mul (contDiffAt_pi.1 h1 e), ?_⟩
  filter_upwards [h2, hct.eventually (isOpen_isShort.mem_nhds h)] with t h3 h4
  funext e
  rw [innerPar_val h4, h3]

/-! ### The isomorphisms -/

lemma inner_dom_subset (h : IsShort l c) : (inner 𝒟 l).dom (innerPar l c) ⊆ 𝒟.dom c := by
  rw [inner_dom, innerPar_of h]; exact shrink_dom_subset h

/-- A point which survives the gluing with the smaller discs. -/
lemma mem_inner_dom_iff (h : IsShort l c) : p ∈ (inner 𝒟 l).dom (innerPar l c) ↔
    ∀ x, c.at' x ≠ 0 → p ∈ (𝒟.chart x).source → l.1 * ‖c.at' x‖ < ‖𝒟.chart x p‖ := by
  rw [inner_dom, innerPar_of h]; exact mem_shrink_dom_iff h

variable (𝒟 l) in
/-- **The maps from the surfaces which are glued with the smaller discs.** -/
def innerMap (c : PlumbingPar X) : (inner 𝒟 l).Glued (innerPar l c) → 𝒟.Glued c :=
  ((inner 𝒟 l).plumb (innerPar l c)).lift (𝒟.proj c)

lemma innerMap_proj (h : IsShort l c) (hp : p ∈ (inner 𝒟 l).dom (innerPar l c)) :
    innerMap 𝒟 l c ((inner 𝒟 l).proj (innerPar l c) p) = 𝒟.proj c p := by
  refine GluingRel.lift_proj (G := (inner 𝒟 l).plumb (innerPar l c)) (fun a b hab => ?_) hp
  obtain ⟨ξ, hξ⟩ := hab
  rw [inner_relAt] at hξ
  revert hξ
  rw [innerPar_of h]
  exact fun hξ => (shrink_relAt h hξ).proj_eq

/-- **Smaller discs do not change the glued surface.** -/
theorem exists_innerIso (h : IsShort l c) (hk : 𝒟.AgreesOn k) :
    ∃ φ : ((inner 𝒟 l).glueC (innerPar l c) k (inner_agreesOn hk)).Iso (𝒟.glueC c k hk),
      ∀ ζ, φ.φ ζ = innerMap 𝒟 l c ζ := by
  obtain ⟨φ, hφ⟩ := exists_gluedIso (𝒟 := inner 𝒟 l) (c := innerPar l c) (Y := 𝒟.glueC c k hk) (inner_agreesOn hk)
    (P := 𝒟.proj c) (fun p hp => by
      refine holMapAt_of_hasMFDerivAt (GluingRel.continuousAt_proj (G := 𝒟.plumb c) (inner_dom_subset h hp)) ?_
      filter_upwards [(SmallDiskStructure.isOpen_dom (𝒟 := inner 𝒟 l) (c := innerPar l c)).mem_nhds hp] with s hs
      exact intertwines_proj hk (inner_dom_subset h hs))
    (fun ζ => by
      obtain ⟨p, hp, h1⟩ := shrink_surjOn (l := l) h ζ
      exact ⟨p, by rw [inner_dom, innerPar_of h]; exact hp, h1⟩)
    (fun p hp s hs => by
      have hp' := hp
      have hs' := hs
      rw [inner_dom, innerPar_of h] at hp' hs'
      simp only [inner_relAt, innerPar_of h]
      constructor
      · exact shrink_injOn h hp' hs'
      · rintro (rfl | ⟨x, hx⟩)
        · rfl
        · exact (shrink_relAt h hx).proj_eq)
    (fun i => rfl) (fun e => by
      change (∃ y : nodalPts X, _ ∧ _) ↔ _
      exact exists_congr fun y => and_congr_left fun _ => (innerPar_eq_zero_iff h y).symm)
  refine ⟨φ, fun ζ => ?_⟩
  obtain ⟨p, hp, rfl⟩ := GluingRel.exists_rep (G := (inner 𝒟 l).plumb (innerPar l c)) ζ
  exact (hφ p hp).trans (innerMap_proj h hp).symm

lemma innerMap_bijective (h : IsShort l c) : Bijective (innerMap 𝒟 l c) := by
  obtain ⟨φ, hφ⟩ := exists_innerIso (𝒟 := 𝒟) (k := X.j) h fun _ _ _ => rfl
  have : innerMap 𝒟 l c = φ.φ := funext fun ζ => (hφ ζ).symm
  rw [this]; exact φ.φ.bijective

lemma glued_nonempty (𝒟 : SmallDiskStructure X) (c : PlumbingPar X) : Nonempty (𝒟.Glued c) :=
  ⟨𝒟.proj c (𝒟.plumb c).nonempty_dom.choose⟩

variable (𝒟 l) in
/-- The inverse maps. -/
def innerInv (c : PlumbingPar X) : 𝒟.Glued c → (inner 𝒟 l).Glued (innerPar l c) :=
  have := glued_nonempty (inner 𝒟 l) (innerPar l c)
  invFun (innerMap 𝒟 l c)

lemma innerInv_map (h : IsShort l c) (ζ : (inner 𝒟 l).Glued (innerPar l c)) :
    innerInv 𝒟 l c (innerMap 𝒟 l c ζ) = ζ :=
  have := glued_nonempty (inner 𝒟 l) (innerPar l c)
  leftInverse_invFun (innerMap_bijective h).1 ζ

lemma innerMap_inv (h : IsShort l c) (ζ : 𝒟.Glued c) : innerMap 𝒟 l c (innerInv 𝒟 l c ζ) = ζ :=
  have := glued_nonempty (inner 𝒟 l) (innerPar l c)
  rightInverse_invFun (innerMap_bijective h).2 ζ

lemma innerInv_proj (h : IsShort l c) (hp : p ∈ (inner 𝒟 l).dom (innerPar l c)) :
    innerInv 𝒟 l c (𝒟.proj c p) = (inner 𝒟 l).proj (innerPar l c) p := by
  rw [← innerMap_proj h hp, innerInv_map h]

/-- The inverse as an isomorphism. -/
theorem exists_innerIso_symm (h : IsShort l c) (hk : 𝒟.AgreesOn k) :
    ∃ φ : (𝒟.glueC c k hk).Iso ((inner 𝒟 l).glueC (innerPar l c) k (inner_agreesOn hk)),
      ∀ ζ, φ.φ ζ = innerInv 𝒟 l c ζ := by
  obtain ⟨φ, hφ⟩ := exists_innerIso (l := l) h hk
  refine ⟨φ.symm, fun ζ => ?_⟩
  have h1 : φ.φ (φ.symm.φ ζ) = ζ := φ.φ.apply_symm_apply ζ
  conv_rhs => rw [← h1, hφ, innerInv_map h]

section Smooth

variable {T W : Type*} [TopologicalSpace T] [NormedAddCommGroup W] [NormedSpace ℝ W] {θ : T → W}
  {c : T → PlumbingPar X} {t₀ : T}

/-- **The maps form a core-smooth family.** -/
theorem coreSmoothAt_innerMap (θ : T → W) (hc : ContinuousAt c t₀) (h : IsShort l (c t₀)) :
    CoreSmoothAt (inner 𝒟 l) 𝒟 θ (fun t => innerPar l (c t)) c (fun t => innerMap 𝒟 l (c t)) t₀ := by
  refine coreSmoothAt_of_proj (NodalSurface.Iso.refl X) ?_
    (ContinuousAt.comp (g := innerPar l) (continuousAt_innerPar h) hc)
  filter_upwards [hc.eventually (isOpen_isShort.mem_nhds h)] with t ht p hp
  exact ⟨inner_dom_subset ht hp, innerMap_proj ht hp⟩

/-- **The inverse maps form a core-smooth family.** -/
theorem coreSmoothAt_innerInv [CompleteSpace W] (hθ : ContinuousAt θ t₀) (hs : SmoothPar θ c t₀) (hc : ContinuousAt c t₀)
    (h : IsShort l (c t₀)) :
    CoreSmoothAt 𝒟 (inner 𝒟 l) θ c (fun t => innerPar l (c t)) (fun t => innerInv 𝒟 l (c t)) t₀ := by
  obtain ⟨φ, hφ⟩ := exists_innerIso (𝒟 := 𝒟) (k := X.j) h fun _ _ _ => rfl
  refine CoreSmoothAt.inv (coreSmoothAt_innerMap (𝒟 := 𝒟) θ hc h) hθ
    (ContinuousAt.comp (g := innerPar l) (continuousAt_innerPar h) hc) hs φ.φ (fun ζ => (hφ ζ).symm)
    (fun p hp hn => ⟨p, inner_dom_subset h hp, hn, (innerMap_proj h hp).symm⟩) ?_
  filter_upwards [hc.eventually (isOpen_isShort.mem_nhds h)] with t ht ζ using innerInv_map ht ζ

end Smooth

/-! ### The frozen surface -/

namespace FrozenBase

variable {c₀ : PlumbingPar X} {k₀ : AlmostComplexStructure E2 X.S}

/-- **The frozen surface `Y ≅ (S_{c₀}, k₀)`**, with the smaller discs. -/
def ofIso (l : SphereScale) (hc : IsShort l c₀) (hk : 𝒟.AgreesOn k₀) (ψ : (𝒟.glueC c₀ k₀ hk).Iso Y) : FrozenBase X Y where
  𝒟 := inner 𝒟 l
  c₀ := innerPar l c₀
  k₀ := k₀
  agrees := inner_agreesOn hk
  std := inner_std hk
  ψ := (exists_innerIso hc hk).choose.trans ψ

lemma ofIso_q (hc : IsShort l c₀) (hk : 𝒟.AgreesOn k₀) (ψ : (𝒟.glueC c₀ k₀ hk).Iso Y)
    (hp : p ∈ (inner 𝒟 l).dom (innerPar l c₀)) : (ofIso l hc hk ψ).q p = ψ.φ (𝒟.proj c₀ p) :=
  congrArg ψ.φ (((exists_innerIso hc hk).choose_spec _).trans (innerMap_proj hc hp))

end FrozenBase

end GWMemoir.General
