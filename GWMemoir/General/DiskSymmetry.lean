import GWMemoir.General.GluedNecks
import GWMemoir.Groupoid
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.Schwarz

/-!
# The action of automorphisms on small disk structures and gluing parameters

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, Definition 2.3 (the
invariance of `|D|` under the automorphism group) and pp. 17–18 (the numbers `σ_{x,y}(g)`, the
representation on the gluing parameters, the isomorphisms `g_a : α_{(a,v)} → α_{g ∗ (a,v)}`).

The memoir considers automorphisms `g` of `(S, j, M, D)`.  Here `g : X.Iso Y` is an isomorphism
between two noded Riemann surfaces with small disk structures `𝒟`, `𝒟'`; the automorphisms are the
case `X = Y`, `𝒟 = 𝒟'`, and changes of the small disk structure by rotations are also covered.

* `nodalMap g : nodalPts X → nodalPts Y`, `nodalMap_partner`.
* `MapsDisks g 𝒟 𝒟'`: `g` maps the union `|D|` of the closed discs onto `|D'|`; `IsInvariant 𝒟 G`:
  the condition of Definition 2.3 for a set `G` of automorphisms.
* **`MapsDisks.image_cdisk`**: `g` maps `D_x` onto `D'_{g(x)}`.
* **`MapsDisks.chart_apply`** (Schwarz lemma): `g` is a rotation of the discs,
  `z_{g(x)}(g(p)) = u_x(g) z_x(p)` with `u_x(g) = rot g x`, `|u_x(g)| = 1`; `rot_trans`.
* **The twist** `σ_{x,y}(g) = u_x(g) u_y(g)`: `twist_partner` (independent of the order of the
  pair), `twist_trans`: `σ_{x,y}(h g) = σ_{g(x),g(y)}(h) σ_{x,y}(g)`; `twist_spec`: it is the number
  defined in the memoir through the complex anti-linear maps `φ_{x,y} : T_y S → T_x S`.
* **The action on parameters** `mapN g`: `(g ∗ a)_{g(x),g(y)} = σ_{x,y}(g) a_{x,y}`, a linear map
  with `mapN_refl`, `mapN_trans`; `PlumbingPar.map`, `GluingPar.map`, and
  `GluingPar.map_toPlumbing`: `c(g ∗ a) = g ∗ c(a)`.
* **`glueCIso`, `glueIso`**: the canonical isomorphism `g_a : (S_a, k_a, M_a, D_a) →
  (S_{g ∗ a}, k'_{g ∗ a}, M_{g ∗ a}, D_{g ∗ a})` for `g` holomorphic from `k` to `k'`;
  `glueCIso_proj`: `g_a [p] = [g(p)]`; `glueCIso_neckMap`: on a neck it is the rotation by
  `u_x(g)`; `glueCIso_refl`, `glueCIso_trans`: functoriality in `g`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} {X Y Z : NodalSurface m}

/-! ## 1. The map of nodal points -/

lemma iso_mem_nodes (g : X.Iso Y) {x y : X.S} (h : s(x, y) ∈ X.nodes) :
    s(g.φ x, g.φ y) ∈ Y.nodes := by rw [← g.nodes]; exact ⟨_, h, rfl⟩

/-- The map of nodal points induced by an isomorphism. -/
def nodalMap (g : X.Iso Y) (x : nodalPts X) : nodalPts Y :=
  ⟨g.φ x.1, (mem_nodalPts_of_mem_nodes (iso_mem_nodes g (pair_mem x))).1⟩

@[simp] lemma nodalMap_coe (g : X.Iso Y) (x : nodalPts X) : (nodalMap g x).1 = g.φ x.1 := rfl

@[simp] lemma nodalMap_partner (g : X.Iso Y) (x : nodalPts X) :
    nodalMap g (partner x) = partner (nodalMap g x) :=
  mem_nodes_iff.1 (iso_mem_nodes g (pair_mem x))

@[simp] lemma nodalMap_refl (x : nodalPts X) : nodalMap (NodalSurface.Iso.refl X) x = x := rfl

lemma nodalMap_trans (g : X.Iso Y) (h : Y.Iso Z) (x : nodalPts X) :
    nodalMap (g.trans h) x = nodalMap h (nodalMap g x) := rfl

@[simp] lemma nodalMap_symm_apply (g : X.Iso Y) (x : nodalPts X) :
    nodalMap g.symm (nodalMap g x) = x := Subtype.ext (g.symm_apply_apply x.1)

@[simp] lemma nodalMap_apply_symm (g : X.Iso Y) (y : nodalPts Y) :
    nodalMap g (nodalMap g.symm y) = y := Subtype.ext (g.apply_symm_apply y.1)

lemma nodalMap_injective (g : X.Iso Y) : Injective (nodalMap g) :=
  LeftInverse.injective (g := nodalMap g.symm) (nodalMap_symm_apply g)

lemma nodalMap_surjective (g : X.Iso Y) : Surjective (nodalMap g) := fun y =>
  ⟨_, nodalMap_apply_symm g y⟩

/-! ## 2. Isomorphisms mapping discs to discs -/

/-- `g` maps the union of the closed discs of `𝒟` onto the one of `𝒟'`. -/
def MapsDisks (g : X.Iso Y) (𝒟 : SmallDiskStructure X) (𝒟' : SmallDiskStructure Y) : Prop :=
  g.φ '' 𝒟.union = 𝒟'.union

/-- **The invariance in Definition 2.3**: the union `|D|` of the discs is invariant under a set `G`
of automorphisms. -/
def SmallDiskStructure.IsInvariant (𝒟 : SmallDiskStructure X) (G : Set (X.Iso X)) : Prop :=
  ∀ g ∈ G, MapsDisks g 𝒟 𝒟

variable {𝒟 : SmallDiskStructure X} {𝒟' : SmallDiskStructure Y} {𝒟'' : SmallDiskStructure Z}
  {g : X.Iso Y} {h : Y.Iso Z}

lemma mapsDisks_refl (𝒟 : SmallDiskStructure X) :
    MapsDisks (NodalSurface.Iso.refl X) 𝒟 𝒟 := by
  have : ((NodalSurface.Iso.refl X).φ : X.S → X.S) = id := rfl
  rw [MapsDisks, this, image_id]

namespace MapsDisks

lemma symm (hg : MapsDisks g 𝒟 𝒟') : MapsDisks g.symm 𝒟' 𝒟 := by
  rw [MapsDisks, ← hg, image_image]
  simp only [NodalSurface.Iso.symm_apply_apply, image_id']

lemma trans (hg : MapsDisks g 𝒟 𝒟') (hh : MapsDisks h 𝒟' 𝒟'') :
    MapsDisks (g.trans h) 𝒟 𝒟'' := by
  rw [MapsDisks, ← hh, ← hg, image_image]; rfl

private lemma mapsTo_aux (hg : MapsDisks g 𝒟 𝒟') (x : nodalPts X) {p : X.S}
    (hp : p ∈ 𝒟.cdisk x 1) : g.φ p ∈ 𝒟'.cdisk (nodalMap g x) 1 := by
  have h1 : IsPreconnected (g.φ '' 𝒟.cdisk x 1) :=
    (SmallDiskStructure.isPreconnected_cdisk x).image _ g.φ.continuous.continuousOn
  have h2 : IsClosed (⋃ y : {y // y ≠ nodalMap g x}, 𝒟'.cdisk y.1 1) :=
    isClosed_iUnion_of_finite fun y => SmallDiskStructure.isClosed_cdisk y.1 le_rfl
  have hgx : g.φ x.1 ∈ 𝒟'.cdisk (nodalMap g x) 1 :=
    SmallDiskStructure.self_mem_cdisk (nodalMap g x) zero_le_one
  have h3 : g.φ '' 𝒟.cdisk x 1 ⊆ 𝒟'.cdisk (nodalMap g x) 1 ∪
      ⋃ y : {y // y ≠ nodalMap g x}, 𝒟'.cdisk y.1 1 := by
    rintro _ ⟨q, hq, rfl⟩
    have : g.φ q ∈ 𝒟'.union := by
      rw [← hg]; exact ⟨q, SmallDiskStructure.mem_union.2 ⟨x, hq⟩, rfl⟩
    obtain ⟨y, hy⟩ := SmallDiskStructure.mem_union.1 this
    by_cases h : y = nodalMap g x
    · exact Or.inl (h ▸ hy)
    · exact Or.inr (mem_iUnion.2 ⟨⟨y, h⟩, hy⟩)
  have h4 : g.φ '' 𝒟.cdisk x 1 ∩ (𝒟'.cdisk (nodalMap g x) 1 ∩
      ⋃ y : {y // y ≠ nodalMap g x}, 𝒟'.cdisk y.1 1) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro q ⟨-, h1, h2⟩
    obtain ⟨y, hy⟩ := mem_iUnion.1 h2
    exact y.2 (SmallDiskStructure.eq_of_mem hy h1)
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 h1 _ _
    (SmallDiskStructure.isClosed_cdisk (𝒟 := 𝒟') (nodalMap g x) le_rfl) h2 h3 h4 with h | h
  · exact h ⟨p, hp, rfl⟩
  · obtain ⟨y, hy⟩ := mem_iUnion.1
      (h ⟨x.1, SmallDiskStructure.self_mem_cdisk x zero_le_one, rfl⟩)
    exact absurd (SmallDiskStructure.eq_of_mem hy hgx) y.2

/-- **`g` maps the disc `D_x` onto the disc `D'_{g(x)}`.** -/
theorem image_cdisk (hg : MapsDisks g 𝒟 𝒟') (x : nodalPts X) :
    g.φ '' 𝒟.cdisk x 1 = 𝒟'.cdisk (nodalMap g x) 1 := by
  refine Subset.antisymm (image_subset_iff.2 fun p hp => mapsTo_aux hg x hp) fun q hq => ?_
  have := mapsTo_aux hg.symm _ hq
  rw [nodalMap_symm_apply] at this
  exact ⟨_, this, g.apply_symm_apply q⟩

lemma apply_mem_iff (hg : MapsDisks g 𝒟 𝒟') (x : nodalPts X) {p : X.S} :
    g.φ p ∈ 𝒟'.cdisk (nodalMap g x) 1 ↔ p ∈ 𝒟.cdisk x 1 := by
  rw [← hg.image_cdisk]; exact g.φ.injective.mem_set_image

end MapsDisks

/-! ## 3. The rotations -/

/-- The map `z_{g(x)} ∘ g ∘ h̄_x` between coordinate discs. -/
def discMap (g : X.Iso Y) (𝒟 : SmallDiskStructure X) (𝒟' : SmallDiskStructure Y)
    (x : nodalPts X) (z : ℂ) : ℂ := 𝒟'.chart (nodalMap g x) (g.φ (𝒟.pt x z))

/-- **The rotation number** `u_x(g)`: `g` is the rotation `z ↦ u_x(g) z` of the disc coordinates. -/
def rot (g : X.Iso Y) (𝒟 : SmallDiskStructure X) (𝒟' : SmallDiskStructure Y)
    (x : nodalPts X) : ℂ := discMap g 𝒟 𝒟' x 1

namespace MapsDisks

variable (hg : MapsDisks g 𝒟 𝒟') (x : nodalPts X)
include hg

lemma apply_pt_mem {z : ℂ} (hz : ‖z‖ ≤ 1) :
    g.φ (𝒟.pt x z) ∈ 𝒟'.cdisk (nodalMap g x) 1 :=
  (hg.apply_mem_iff x).2 (SmallDiskStructure.pt_mem_cdisk hz hz)

lemma norm_discMap_le {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖discMap g 𝒟 𝒟' x z‖ ≤ 1 :=
  (hg.apply_pt_mem x hz).2

lemma discMap_zero : discMap g 𝒟 𝒟' x 0 = 0 := by
  rw [discMap, SmallDiskStructure.pt_zero]; exact 𝒟'.zero (nodalMap g x)

lemma pt_discMap {z : ℂ} (hz : ‖z‖ ≤ 1) :
    𝒟'.pt (nodalMap g x) (discMap g 𝒟 𝒟' x z) = g.φ (𝒟.pt x z) :=
  SmallDiskStructure.pt_chart (hg.apply_pt_mem x hz).1

lemma differentiableAt_discMap {z : ℂ} (hz : ‖z‖ ≤ 1) :
    DifferentiableAt ℂ (discMap g 𝒟 𝒟' x) z := by
  have hs := (hg.apply_pt_mem x hz).1
  have h1 := (SmallDiskStructure.contMDiffAt_pt (𝒟 := 𝒟) (x := x) hz).mdifferentiableAt (by simp)
  have h2 := g.mdifferentiableAt (𝒟.pt x z)
  have h3 := (SmallDiskStructure.contMDiffAt_chart hs).mdifferentiableAt (by simp)
  have hd : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (discMap g 𝒟 𝒟' x) z _ :=
    h3.hasMFDerivAt.comp z (h2.hasMFDerivAt.comp z h1.hasMFDerivAt)
  let dg : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g.φ (𝒟.pt x z)
  let L : ℂ →L[ℝ] ℂ :=
    (Y.areaMD (𝒟'.chart (nodalMap g x)) (g.φ (𝒟.pt x z))).comp (dg.comp (𝒟.dpt x z))
  have hd' : HasFDerivAt (discMap g 𝒟 𝒟' x) L z := hasMFDerivAt_iff_hasFDerivAt.1 hd
  refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨hd'.differentiableAt, ?_⟩
  rw [hd'.fderiv, smul_eq_mul]
  change Y.areaMD (𝒟'.chart (nodalMap g x)) _ (dg (𝒟.dpt x z Complex.I)) =
    Complex.I * Y.areaMD (𝒟'.chart (nodalMap g x)) _ (dg (𝒟.dpt x z 1))
  rw [← (𝒟'.hol _).holo _ hs]
  congr 1
  have h4 := SmallDiskStructure.pt_holo (𝒟 := 𝒟) (x := x) hz 1
  rw [mul_one] at h4
  rw [h4]
  exact g.holo_apply rfl _

/-- **Schwarz**: `|z_{g(x)}(g(p))| ≤ |z_x(p)|`. -/
lemma norm_discMap_le_norm {z : ℂ} (hz : ‖z‖ < 1) : ‖discMap g 𝒟 𝒟' x z‖ ≤ ‖z‖ :=
  Complex.norm_le_norm_of_mapsTo_ball
    (fun w hw => (hg.differentiableAt_discMap x (by simpa using (mem_ball_zero_iff.1 hw).le)
      ).differentiableWithinAt)
    (fun w hw => by simpa using hg.norm_discMap_le x (mem_ball_zero_iff.1 hw).le)
    (hg.discMap_zero x) hz

lemma discMap_symm_discMap {z : ℂ} (hz : ‖z‖ ≤ 1) :
    discMap g.symm 𝒟' 𝒟 (nodalMap g x) (discMap g 𝒟 𝒟' x z) = z := by
  rw [discMap, hg.pt_discMap x hz, nodalMap_symm_apply, NodalSurface.Iso.symm_apply_apply,
    SmallDiskStructure.chart_pt hz]

lemma norm_discMap {z : ℂ} (hz : ‖z‖ < 1) : ‖discMap g 𝒟 𝒟' x z‖ = ‖z‖ := by
  refine le_antisymm (hg.norm_discMap_le_norm x hz) ?_
  have h1 := (hg.norm_discMap_le_norm x hz).trans_lt hz
  have h2 := hg.symm.norm_discMap_le_norm (nodalMap g x) h1
  rwa [hg.discMap_symm_discMap x hz.le] at h2

/-- The map of the coordinate discs is a rotation. -/
lemma discMap_eq {z : ℂ} (hz : ‖z‖ ≤ 1) :
    discMap g 𝒟 𝒟' x z = rot g 𝒟 𝒟' x * z ∧ ‖rot g 𝒟 𝒟' x‖ = 1 := by
  set f := discMap g 𝒟 𝒟' x with hf
  have hd : DifferentiableOn ℂ f (ball 0 1) := fun w hw =>
    (hg.differentiableAt_discMap x (mem_ball_zero_iff.1 hw).le).differentiableWithinAt
  have hm : MapsTo f (ball 0 1) (closedBall (f 0) 1) := fun w hw => by
    rw [hf, hg.discMap_zero x]
    simpa using hg.norm_discMap_le x (mem_ball_zero_iff.1 hw).le
  obtain ⟨u, hu, he⟩ := Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div' hd hm
    ⟨1 / 2, by simp; norm_num, by
      rw [dslope_of_ne _ (by norm_num), slope_def_module, sub_zero, hf, hg.discMap_zero x, sub_zero,
        norm_smul, hg.norm_discMap x (by norm_num)]
      norm_num⟩
  have he' : EqOn f (fun z => z * u) (closedBall 0 1) := by
    have h1 : EqOn f (fun z => z * u) (ball 0 1) := fun w hw => by
      rw [he hw, hf, hg.discMap_zero x]; simp
    refine h1.of_subset_closure (fun w hw => ?_) (by fun_prop) ball_subset_closedBall
      (by rw [closure_ball _ one_ne_zero])
    exact (hg.differentiableAt_discMap x (by simpa using hw)).continuousAt.continuousWithinAt
  have hu1 : rot g 𝒟 𝒟' x = u := by
    change f 1 = u
    rw [he' (by simp)]; exact one_mul u
  refine ⟨?_, by rw [hu1, hu]; norm_num⟩
  rw [he' (by simpa using hz), hu1, mul_comm]

lemma norm_rot : ‖rot g 𝒟 𝒟' x‖ = 1 := (hg.discMap_eq x (z := 0) (by simp)).2

lemma rot_ne_zero : rot g 𝒟 𝒟' x ≠ 0 := norm_ne_zero_iff.1 (by rw [hg.norm_rot]; exact one_ne_zero)

/-- **`g` is a rotation of the discs**: `z_{g(x)}(g(p)) = u_x(g) z_x(p)` for `p ∈ D_x`. -/
theorem chart_apply {p : X.S} (hp : p ∈ 𝒟.cdisk x 1) :
    𝒟'.chart (nodalMap g x) (g.φ p) = rot g 𝒟 𝒟' x * 𝒟.chart x p := by
  rw [← (hg.discMap_eq x hp.2).1, discMap, SmallDiskStructure.pt_chart hp.1]

lemma apply_pt {z : ℂ} (hz : ‖z‖ ≤ 1) :
    g.φ (𝒟.pt x z) = 𝒟'.pt (nodalMap g x) (rot g 𝒟 𝒟' x * z) := by
  rw [← (hg.discMap_eq x hz).1, hg.pt_discMap x hz]

lemma norm_chart_apply {p : X.S} (hp : p ∈ 𝒟.cdisk x 1) :
    ‖𝒟'.chart (nodalMap g x) (g.φ p)‖ = ‖𝒟.chart x p‖ := by
  rw [hg.chart_apply x hp, norm_mul, hg.norm_rot, one_mul]

lemma apply_mem_cdisk_iff {p : X.S} {r : ℝ} (hr : r ≤ 1) :
    g.φ p ∈ 𝒟'.cdisk (nodalMap g x) r ↔ p ∈ 𝒟.cdisk x r := by
  constructor
  · intro h
    have h1 := (hg.apply_mem_iff x).1 (SmallDiskStructure.cdisk_mono hr h)
    exact ⟨h1.1, by rw [← hg.norm_chart_apply x h1]; exact h.2⟩
  · intro h
    have h1 := SmallDiskStructure.cdisk_mono hr h
    exact ⟨((hg.apply_mem_iff x).2 h1).1, by rw [hg.norm_chart_apply x h1]; exact h.2⟩

lemma apply_mem_disk_iff {p : X.S} :
    g.φ p ∈ 𝒟'.disk (nodalMap g x) 1 ↔ p ∈ 𝒟.disk x 1 := by
  constructor
  · intro h
    have h1 := (hg.apply_mem_iff x).1 (SmallDiskStructure.disk_subset_cdisk _ _ h)
    exact ⟨h1.1, by rw [← hg.norm_chart_apply x h1]; exact h.2⟩
  · intro h
    have h1 := SmallDiskStructure.disk_subset_cdisk _ _ h
    exact ⟨((hg.apply_mem_iff x).2 h1).1, by rw [hg.norm_chart_apply x h1]; exact h.2⟩

end MapsDisks

@[simp] lemma rot_refl (x : nodalPts X) : rot (NodalSurface.Iso.refl X) 𝒟 𝒟 x = 1 := by
  rw [rot, discMap]
  exact SmallDiskStructure.chart_pt (by simp)

/-- The rotation numbers of a composition. -/
lemma rot_trans (hg : MapsDisks g 𝒟 𝒟') (hh : MapsDisks h 𝒟' 𝒟'') (x : nodalPts X) :
    rot (g.trans h) 𝒟 𝒟'' x = rot h 𝒟' 𝒟'' (nodalMap g x) * rot g 𝒟 𝒟' x := by
  have h1 : ‖(1 : ℂ)‖ ≤ 1 := by simp
  have h2 := hh.chart_apply (nodalMap g x) (hg.apply_pt_mem x h1)
  exact h2

/-! ## 4. The twist -/

/-- **The number `σ_{x,y}(g)`** of the memoir (p. 17): the relative twist of the gluing parameter at
the nodal pair of `x`. -/
def twist (g : X.Iso Y) (𝒟 : SmallDiskStructure X) (𝒟' : SmallDiskStructure Y)
    (x : nodalPts X) : ℂ := rot g 𝒟 𝒟' x * rot g 𝒟 𝒟' (partner x)

/-- The twist does not depend on the order of the nodal pair. -/
@[simp] lemma twist_partner (g : X.Iso Y) (x : nodalPts X) :
    twist g 𝒟 𝒟' (partner x) = twist g 𝒟 𝒟' x := by
  rw [twist, twist, partner_partner, mul_comm]

lemma MapsDisks.norm_twist (hg : MapsDisks g 𝒟 𝒟') (x : nodalPts X) :
    ‖twist g 𝒟 𝒟' x‖ = 1 := by rw [twist, norm_mul, hg.norm_rot, hg.norm_rot, one_mul]

@[simp] lemma twist_refl (x : nodalPts X) : twist (NodalSurface.Iso.refl X) 𝒟 𝒟 x = 1 := by
  rw [twist, rot_refl, rot_refl, one_mul]

/-- `σ_{x,y}(h g) = σ_{g(x),g(y)}(h) σ_{x,y}(g)`. -/
theorem twist_trans (hg : MapsDisks g 𝒟 𝒟') (hh : MapsDisks h 𝒟' 𝒟'') (x : nodalPts X) :
    twist (g.trans h) 𝒟 𝒟'' x = twist h 𝒟' 𝒟'' (nodalMap g x) * twist g 𝒟 𝒟' x := by
  rw [twist, twist, twist, rot_trans hg hh, rot_trans hg hh, nodalMap_partner]; ring

/-- The rotation number is the differential of `g` at the nodal point, in the disc coordinates. -/
lemma MapsDisks.areaMD_apply (hg : MapsDisks g 𝒟 𝒟') (x : nodalPts X) (v : E2) :
    Y.areaMD (𝒟'.chart (nodalMap g x)) (g.φ x.1)
        (show E2 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g.φ x.1 v) =
      rot g 𝒟 𝒟' x * X.areaMD (𝒟.chart x) x.1 v := by
  have h1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (𝒟'.chart (nodalMap g x)) (g.φ x.1) :=
    (SmallDiskStructure.contMDiffAt_chart (𝒟'.mem (nodalMap g x))).mdifferentiableAt (by simp)
  have a1 := mfderiv_comp x.1 h1 (g.mdifferentiableAt x.1)
  let L : ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.toSpanSingleton ℂ (rot g 𝒟 𝒟' x)).restrictScalars ℝ
  have d1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂ => w * rot g 𝒟 𝒟' x) (𝒟.chart x x.1) L := by
    have : HasDerivAt (fun w : ℂ => w * rot g 𝒟 𝒟' x) (rot g 𝒟 𝒟' x) (𝒟.chart x x.1) := by
      simpa using (hasDerivAt_id (𝒟.chart x x.1)).mul_const (rot g 𝒟 𝒟' x)
    exact (this.hasFDerivAt.restrictScalars ℝ).hasMFDerivAt
  have a2 := d1.comp x.1 ((SmallDiskStructure.contMDiffAt_chart
    (𝒟.mem x)).mdifferentiableAt (by simp)).hasMFDerivAt
  have a3 : (𝒟'.chart (nodalMap g x) ∘ g.φ) =ᶠ[𝓝 x.1]
      ((fun w : ℂ => w * rot g 𝒟 𝒟' x) ∘ 𝒟.chart x) := by
    filter_upwards [(SmallDiskStructure.isOpen_disk x 1).mem_nhds
      (SmallDiskStructure.self_mem_disk (𝒟 := 𝒟) x one_pos)] with p hp
    rw [comp_apply, comp_apply, hg.chart_apply x (SmallDiskStructure.disk_subset_cdisk _ _ hp),
      mul_comm]
  rw [a3.mfderiv_eq, a2.mfderiv] at a1
  refine (congrArg (fun T : E2 →L[ℝ] ℂ => T v) a1).symm.trans ?_
  change L (X.areaMD (𝒟.chart x) x.1 v) = _
  change X.areaMD (𝒟.chart x) x.1 v • rot g 𝒟 𝒟' x = _
  rw [smul_eq_mul, mul_comm]

variable (𝒟) in
/-- **The complex anti-linear map** `φ_{x,y} : T_y S → T_x S`, `y = partner x`, which is the complex
conjugation in the coordinates of the discs (p. 17). -/
def antiMap (x : nodalPts X) : E2 →L[ℝ] E2 :=
  (𝒟.dpt x 0).comp ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp
    (X.areaMD (𝒟.chart (partner x)) (partner x).1))

lemma areaMD_antiMap (x : nodalPts X) (w : E2) :
    X.areaMD (𝒟.chart x) x.1 (antiMap 𝒟 x w) =
      conj (X.areaMD (𝒟.chart (partner x)) (partner x).1 w) := by
  have := SmallDiskStructure.areaMD_dpt (𝒟 := 𝒟) (x := x) (z := 0) (by simp)
    (conj (X.areaMD (𝒟.chart (partner x)) (partner x).1 w))
  rwa [SmallDiskStructure.pt_zero] at this

/-- **The memoir's definition of `σ_{x,y}(g)`** (p. 17): the composition
`φ_{x,y} ∘ Tg(y)⁻¹ ∘ φ_{g(y),g(x)} ∘ Tg(x) : T_x S → T_x S` is the multiplication by `σ_{x,y}(g)`,
in the coordinate of `D_x`.  Here `w = Tg(y)⁻¹ (φ_{g(y),g(x)} (Tg(x) v))`. -/
theorem twist_spec (hg : MapsDisks g 𝒟 𝒟') (x : nodalPts X) (v w : E2)
    (hw : (show E2 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g.φ (partner x).1 w) =
      antiMap 𝒟' (partner (nodalMap g x)) (show E2 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g.φ x.1 v)) :
    X.areaMD (𝒟.chart x) x.1 (antiMap 𝒟 x w) =
      twist g 𝒟 𝒟' x * X.areaMD (𝒟.chart x) x.1 v := by
  have h1 := hg.areaMD_apply (partner x) w
  have h2 := areaMD_antiMap (𝒟 := 𝒟') (partner (nodalMap g x))
    (show E2 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g.φ x.1 v)
  rw [hw, nodalMap_partner] at h1
  have h3 : g.φ (partner x).1 = (partner (nodalMap g x)).1 := by rw [← nodalMap_partner]; rfl
  rw [h3, h2, partner_partner] at h1
  have h4 := hg.areaMD_apply x v
  have h4' : Y.areaMD (𝒟'.chart (nodalMap g x)) (nodalMap g x).1
      (show E2 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g.φ x.1 v) = _ := h4
  rw [h4'] at h1
  rw [areaMD_antiMap, twist]
  have h5 := congrArg (starRingEnd ℂ) h1
  rw [Complex.conj_conj, map_mul] at h5
  have h6 : rot g 𝒟 𝒟' (partner x) * conj (rot g 𝒟 𝒟' (partner x)) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hg.norm_rot]; simp
  calc conj (X.areaMD (𝒟.chart (partner x)) (partner x).1 w)
      = rot g 𝒟 𝒟' (partner x) * conj (rot g 𝒟 𝒟' (partner x)) *
          conj (X.areaMD (𝒟.chart (partner x)) (partner x).1 w) := by rw [h6, one_mul]
    _ = _ := by rw [mul_assoc, ← h5]; ring

/-! ## 5. The action on the gluing parameters -/

/-- The nodal pair `{g⁻¹(x), g⁻¹(y)}`, through a nodal point of it. -/
def preNode (g : X.Iso Y) (e : Y.nodes) : nodalPts X := nodalMap g.symm (exists_nodeOf e).choose

lemma preNode_nodeOf (g : X.Iso Y) (x : nodalPts X) :
    preNode g (nodeOf (nodalMap g x)) = x ∨ preNode g (nodeOf (nodalMap g x)) = partner x := by
  have h := (exists_nodeOf (nodeOf (nodalMap g x))).choose_spec
  rcases nodeOf_eq_iff.1 h.symm with h | h
  · left; rw [preNode, h, nodalMap_symm_apply]
  · right; rw [preNode, h, ← nodalMap_partner, nodalMap_symm_apply]

/-- **The representation on the gluing parameters** (p. 17): `(g ∗ a)_{g(x),g(y)} = σ_{x,y}(g)
a_{x,y}`, as a complex linear map between the spaces of maps `D → ℂ`. -/
def mapN (g : X.Iso Y) (𝒟 : SmallDiskStructure X) (𝒟' : SmallDiskStructure Y) :
    (X.nodes → ℂ) →ₗ[ℂ] (Y.nodes → ℂ) where
  toFun a e := twist g 𝒟 𝒟' (preNode g e) * a (nodeOf (preNode g e))
  map_add' a b := by ext e; simp [mul_add]
  map_smul' r a := by ext e; simp; ring

/-- `(g ∗ a)_{g(x),g(y)} = σ_{x,y}(g) a_{x,y}`. -/
theorem mapN_apply (g : X.Iso Y) (a : X.nodes → ℂ) (x : nodalPts X) :
    mapN g 𝒟 𝒟' a (nodeOf (nodalMap g x)) = twist g 𝒟 𝒟' x * a (nodeOf x) := by
  change twist g 𝒟 𝒟' (preNode g _) * a (nodeOf (preNode g _)) = _
  rcases preNode_nodeOf g x with h | h <;> rw [h]
  rw [twist_partner, nodeOf_partner]

lemma funext_nodalMap (g : X.Iso Y) {b b' : Y.nodes → ℂ}
    (h : ∀ x, b (nodeOf (nodalMap g x)) = b' (nodeOf (nodalMap g x))) : b = b' := by
  funext e
  obtain ⟨y, rfl⟩ := exists_nodeOf e
  obtain ⟨x, rfl⟩ := nodalMap_surjective g y
  exact h x

@[simp] lemma mapN_refl (a : X.nodes → ℂ) : mapN (NodalSurface.Iso.refl X) 𝒟 𝒟 a = a :=
  funext_nodalMap (NodalSurface.Iso.refl X) fun x => by
    rw [mapN_apply, twist_refl, one_mul]; rfl

/-- `(h g) ∗ a = h ∗ (g ∗ a)`. -/
theorem mapN_trans (hg : MapsDisks g 𝒟 𝒟') (hh : MapsDisks h 𝒟' 𝒟'') (a : X.nodes → ℂ) :
    mapN (g.trans h) 𝒟 𝒟'' a = mapN h 𝒟' 𝒟'' (mapN g 𝒟 𝒟' a) :=
  funext_nodalMap (g.trans h) fun x => by
    rw [mapN_apply, nodalMap_trans, mapN_apply, mapN_apply, twist_trans hg hh, mul_assoc]

lemma MapsDisks.norm_mapN (hg : MapsDisks g 𝒟 𝒟') (a : X.nodes → ℂ) (x : nodalPts X) :
    ‖mapN g 𝒟 𝒟' a (nodeOf (nodalMap g x))‖ = ‖a (nodeOf x)‖ := by
  rw [mapN_apply, norm_mul, hg.norm_twist, one_mul]

lemma MapsDisks.norm_mapN_lt (hg : MapsDisks g 𝒟 𝒟') {a : X.nodes → ℂ} {r : ℝ}
    (ha : ∀ e, ‖a e‖ < r) (e : Y.nodes) : ‖mapN g 𝒟 𝒟' a e‖ < r := by
  obtain ⟨y, rfl⟩ := exists_nodeOf e
  obtain ⟨x, rfl⟩ := nodalMap_surjective g y
  rw [hg.norm_mapN]; exact ha _

/-- The action on plumbing parameters. -/
def PlumbingPar.map (hg : MapsDisks g 𝒟 𝒟') (c : PlumbingPar X) : PlumbingPar Y :=
  ⟨mapN g 𝒟 𝒟' c.1, hg.norm_mapN_lt c.2⟩

/-- The action `a ↦ g ∗ a` on gluing parameters. -/
def GluingPar.map (hg : MapsDisks g 𝒟 𝒟') (a : GluingPar X) : GluingPar Y :=
  ⟨mapN g 𝒟 𝒟' a.1, hg.norm_mapN_lt a.2⟩

@[simp] lemma PlumbingPar.map_at (hg : MapsDisks g 𝒟 𝒟') (c : PlumbingPar X) (x : nodalPts X) :
    (c.map hg).at' (nodalMap g x) = twist g 𝒟 𝒟' x * c.at' x := mapN_apply g c.1 x

@[simp] lemma GluingPar.map_at (hg : MapsDisks g 𝒟 𝒟') (a : GluingPar X) (x : nodalPts X) :
    (a.map hg).at' (nodalMap g x) = twist g 𝒟 𝒟' x * a.at' x := mapN_apply g a.1 x

/-- **The gluing constants are equivariant**: `c(g ∗ a) = g ∗ c(a)`. -/
theorem GluingPar.map_toPlumbing (hg : MapsDisks g 𝒟 𝒟') (a : GluingPar X) :
    (a.map hg).toPlumbing = a.toPlumbing.map hg := by
  refine PlumbingPar.ext' fun y => ?_
  obtain ⟨x, rfl⟩ := nodalMap_surjective g y
  rw [GluingPar.toPlumbing_at, GluingPar.map_at, PlumbingPar.map_at, GluingPar.toPlumbing_at,
    gluingConst_mul (hg.norm_twist x)]

/-! ## 6. The canonical isomorphisms -/

section Iso

variable {c : PlumbingPar X} {c' : PlumbingPar Y} {c'' : PlumbingPar Z}

/-- `c' = g ∗ c`, as a relation. -/
def Transports (g : X.Iso Y) (𝒟 : SmallDiskStructure X) (𝒟' : SmallDiskStructure Y)
    (c : PlumbingPar X) (c' : PlumbingPar Y) : Prop :=
  ∀ x, c'.at' (nodalMap g x) = twist g 𝒟 𝒟' x * c.at' x

lemma transports_map (hg : MapsDisks g 𝒟 𝒟') (c : PlumbingPar X) :
    Transports g 𝒟 𝒟' c (c.map hg) := PlumbingPar.map_at hg c

lemma transports_refl (c : PlumbingPar X) : Transports (NodalSurface.Iso.refl X) 𝒟 𝒟 c c :=
  fun x => by rw [twist_refl, one_mul]; rfl

lemma Transports.trans (hg : MapsDisks g 𝒟 𝒟') (hh : MapsDisks h 𝒟' 𝒟'')
    (hc : Transports g 𝒟 𝒟' c c') (hc' : Transports h 𝒟' 𝒟'' c' c'') :
    Transports (g.trans h) 𝒟 𝒟'' c c'' := fun x => by
  rw [nodalMap_trans, hc', hc, twist_trans hg hh, mul_assoc]

variable (hg : MapsDisks g 𝒟 𝒟') (hc : Transports g 𝒟 𝒟' c c')
include hg hc

lemma Transports.norm_at (x : nodalPts X) : ‖c'.at' (nodalMap g x)‖ = ‖c.at' x‖ := by
  rw [hc, norm_mul, hg.norm_twist, one_mul]

lemma Transports.at_eq_zero (x : nodalPts X) : c'.at' (nodalMap g x) = 0 ↔ c.at' x = 0 := by
  rw [← norm_eq_zero, hc.norm_at hg, norm_eq_zero]

lemma Transports.mem_dom_iff (p : X.S) : g.φ p ∈ 𝒟'.dom c' ↔ p ∈ 𝒟.dom c := by
  have key : ∀ x, g.φ p ∈ 𝒟'.cdisk (nodalMap g x) ‖c'.at' (nodalMap g x)‖ ↔
      p ∈ 𝒟.cdisk x ‖c.at' x‖ := fun x => by
    rw [hc.norm_at hg, hg.apply_mem_cdisk_iff x (c.norm_lt x).le]
  constructor
  · intro h x h0 hx
    exact h (nodalMap g x) (mt (hc.at_eq_zero hg x).1 h0) ((key x).2 hx)
  · intro h y h0 hy
    obtain ⟨x, rfl⟩ := nodalMap_surjective g y
    exact h x (mt (hc.at_eq_zero hg x).2 h0) ((key x).1 hy)

lemma Transports.relAt_iff (x : nodalPts X) (p q : X.S) :
    𝒟'.RelAt c' (nodalMap g x) (g.φ p) (g.φ q) ↔ 𝒟.RelAt c x p q := by
  rw [SmallDiskStructure.RelAt, SmallDiskStructure.RelAt, Ne, Ne, hc.at_eq_zero hg x,
    ← nodalMap_partner, hg.apply_mem_disk_iff, hg.apply_mem_disk_iff]
  refine and_congr_right fun _ => and_congr_right fun hp => and_congr_right fun hq => ?_
  rw [hg.chart_apply x (SmallDiskStructure.disk_subset_cdisk _ _ hp),
    hg.chart_apply _ (SmallDiskStructure.disk_subset_cdisk _ _ hq), hc x, twist]
  have h0 := mul_ne_zero (hg.rot_ne_zero x) (hg.rot_ne_zero (partner x))
  constructor
  · intro h; refine mul_left_cancel₀ h0 ?_; rw [← h]; ring
  · intro h; rw [← h]; ring

/-- An isomorphism which maps discs to discs carries the gluing relation for `c` to the one for
`g ∗ c`. -/
theorem Transports.carries : GluingRel.Carries (𝒟.plumb c) (𝒟'.plumb c') g.φ where
  dom p := hc.mem_dom_iff hg p
  rel p q := by
    constructor
    · rintro ⟨y, h⟩
      obtain ⟨x, rfl⟩ := nodalMap_surjective g y
      exact ⟨x, (hc.relAt_iff hg x p q).1 h⟩
    · rintro ⟨x, h⟩
      exact ⟨_, (hc.relAt_iff hg x p q).2 h⟩

omit hg hc

/-- `g` is holomorphic from `(S, k)` to `(S', k')`. -/
def IsHolo (g : X.Iso Y) (k : AlmostComplexStructure E2 X.S)
    (k' : AlmostComplexStructure E2 Y.S) : Prop :=
  ∀ p, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g.φ p).comp (k.J p) =
    (k'.J (g.φ p)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g.φ p)

lemma isHolo_j (g : X.Iso Y) : IsHolo g X.j Y.j := g.holo

variable {k : AlmostComplexStructure E2 X.S} {k' : AlmostComplexStructure E2 Y.S}
  {k'' : AlmostComplexStructure E2 Z.S} (hk : 𝒟.AgreesOn k) (hk' : 𝒟'.AgreesOn k')
  (hk'' : 𝒟''.AgreesOn k'')

lemma isHolo_refl (k : AlmostComplexStructure E2 X.S) : IsHolo (NodalSurface.Iso.refl X) k k :=
  (NodalSurface.Iso.refl (withJ X k)).holo

lemma IsHolo.trans (hgk : IsHolo g k k') (hhk : IsHolo h k' k'') : IsHolo (g.trans h) k k'' :=
  (NodalSurface.Iso.trans (X := withJ X k) (Y := withJ Y k') (Z := withJ Z k'')
    ⟨g.φ, hgk, g.marked, g.nodes⟩ ⟨h.φ, hhk, h.marked, h.nodes⟩).holo

/-- **The canonical isomorphism** `g_a : (S_c, k_c, M_c, D_c) → (S'_{c'}, k'_{c'}, M'_{c'},
D'_{c'})`, `c' = g ∗ c` (p. 18). -/
def glueCIso (hg : MapsDisks g 𝒟 𝒟') (hc : Transports g 𝒟 𝒟' c c') (hgk : IsHolo g k k') :
    (𝒟.glueC c k hk).Iso (𝒟'.glueC c' k' hk') where
  φ := (hc.carries hg).diffeo
  holo ζ := (hc.carries hg).diffeo_holo (SmallDiskStructure.invariant_plumb hk)
    (SmallDiskStructure.invariant_plumb hk') (fun p _ => hgk p) ζ
  marked i := by
    refine ((hc.carries hg).diffeo_proj (SmallDiskStructure.marked_mem_dom i)).trans ?_
    rw [g.marked]; rfl
  nodes := by
    have key : ∀ x : nodalPts X, c.at' x = 0 → (hc.carries hg).diffeo (𝒟.proj c x.1) =
        𝒟'.proj c' (nodalMap g x).1 := fun x h0 =>
      (hc.carries hg).diffeo_proj ((SmallDiskStructure.nodal_mem_dom_iff x).2 h0)
    ext e
    constructor
    · rintro ⟨_, ⟨x, h0, rfl⟩, rfl⟩
      refine ⟨nodalMap g x, (hc.at_eq_zero hg x).2 h0, ?_⟩
      rw [← nodalMap_partner]
      exact congrArg₂ (fun a b => s(a, b)) (key x h0) (key _ (by rwa [c.at_partner]))
    · rintro ⟨y, h0, rfl⟩
      obtain ⟨x, rfl⟩ := nodalMap_surjective g y
      have h0' := (hc.at_eq_zero hg x).1 h0
      refine ⟨_, ⟨x, h0', rfl⟩, ?_⟩
      rw [← nodalMap_partner]
      exact congrArg₂ (fun a b => s(a, b)) (key x h0') (key _ (by rwa [c.at_partner]))

variable {hk hk' hk''}

/-- `g_a [p] = [g(p)]`. -/
@[simp] theorem glueCIso_proj (hg : MapsDisks g 𝒟 𝒟') (hc : Transports g 𝒟 𝒟' c c')
    (hgk : IsHolo g k k') {p : X.S} (hp : p ∈ 𝒟.dom c) :
    (glueCIso hk hk' hg hc hgk).φ (𝒟.proj c p) = 𝒟'.proj c' (g.φ p) :=
  (hc.carries hg).diffeo_proj hp

/-- On a neck `g_a` is the rotation by `u_x(g)`. -/
theorem glueCIso_neckMap (hg : MapsDisks g 𝒟 𝒟') (hc : Transports g 𝒟 𝒟' c c')
    (hgk : IsHolo g k k') {x : nodalPts X} (h0 : c.at' x ≠ 0) {z : ℂ} (hz1 : ‖c.at' x‖ ≤ ‖z‖)
    (hz2 : ‖z‖ ≤ 1) :
    (glueCIso hk hk' hg hc hgk).φ (𝒟.neckMap c x z) =
      𝒟'.neckMap c' (nodalMap g x) (rot g 𝒟 𝒟' x * z) := by
  have hz0 := (norm_pos_iff.2 h0).trans_le hz1
  rcases hz1.lt_or_eq with h1 | h1
  · rw [SmallDiskStructure.neckMap_of_lt h1, glueCIso_proj hg hc hgk
      (SmallDiskStructure.pt_mem_dom h1 hz2), hg.apply_pt x hz2, SmallDiskStructure.neckMap_of_lt]
    rwa [hc.norm_at hg, norm_mul, hg.norm_rot, one_mul]
  · have h2 : ‖z‖ < 1 := h1 ▸ c.norm_lt x
    have h3 : ‖c.at' x / z‖ = 1 := by rw [norm_div, h1, div_self hz0.ne']
    have h4 : ¬ ‖c'.at' (nodalMap g x)‖ < ‖rot g 𝒟 𝒟' x * z‖ := by
      rw [hc.norm_at hg, norm_mul, hg.norm_rot, one_mul, h1]; exact lt_irrefl _
    rw [SmallDiskStructure.neckMap_eq_of_lt_one h0 hz1 h2, glueCIso_proj hg hc hgk
      (SmallDiskStructure.pt_mem_dom (by rw [c.at_partner, h3]; exact c.norm_lt x) h3.le),
      hg.apply_pt _ h3.le, SmallDiskStructure.neckMap, if_neg h4, nodalMap_partner, hc x, twist]
    congr 2
    have := hg.rot_ne_zero x
    have := norm_pos_iff.1 hz0
    field_simp

/-- **Functoriality**: the identity induces the identity. -/
theorem glueCIso_refl :
    glueCIso hk hk (mapsDisks_refl 𝒟) (transports_refl c) (isHolo_refl k) =
      NodalSurface.Iso.refl _ := by
  refine NodalSurface.Iso.ext fun ζ => ?_
  obtain ⟨p, hp, rfl⟩ := SmallDiskStructure.lifts_nonempty (𝒟 := 𝒟) (c := c) ζ
  exact glueCIso_proj _ _ _ hp

/-- **Functoriality**: `(h g)_a = h_{g ∗ a} ∘ g_a`. -/
theorem glueCIso_trans (hg : MapsDisks g 𝒟 𝒟') (hc : Transports g 𝒟 𝒟' c c')
    (hgk : IsHolo g k k') (hh : MapsDisks h 𝒟' 𝒟'') (hc' : Transports h 𝒟' 𝒟'' c' c'')
    (hhk : IsHolo h k' k'') :
    glueCIso hk hk'' (hg.trans hh) (hc.trans hg hh hc') (hgk.trans hhk) =
      (glueCIso hk hk' hg hc hgk).trans (glueCIso hk' hk'' hh hc' hhk) := by
  refine NodalSurface.Iso.ext fun ζ => ?_
  obtain ⟨p, hp, rfl⟩ := SmallDiskStructure.lifts_nonempty (𝒟 := 𝒟) (c := c) ζ
  refine (glueCIso_proj _ _ _ hp).trans ?_
  refine Eq.symm ((congrArg (glueCIso hk' hk'' hh hc' hhk).φ (glueCIso_proj hg hc hgk hp)).trans ?_)
  exact glueCIso_proj hh hc' hhk ((hc.mem_dom_iff hg p).2 hp)

variable (hk hk') in
/-- **The canonical isomorphism** `g_a : α_{(a, k)} → α_{(g ∗ a, k')}` (p. 18) for gluing parameters
`a`. -/
def glueIso (hg : MapsDisks g 𝒟 𝒟') (hgk : IsHolo g k k') (a : GluingPar X) :
    (𝒟.glue a k hk).Iso (𝒟'.glue (a.map hg) k' hk') :=
  glueCIso hk hk' hg (fun x => by rw [GluingPar.map_toPlumbing]; exact PlumbingPar.map_at hg _ x)
    hgk

@[simp] lemma glueIso_proj (hg : MapsDisks g 𝒟 𝒟') (hgk : IsHolo g k k') (a : GluingPar X)
    {p : X.S} (hp : p ∈ 𝒟.dom a.toPlumbing) :
    (glueIso hk hk' hg hgk a).φ (𝒟.proj a.toPlumbing p) =
      𝒟'.proj (a.map hg).toPlumbing (g.φ p) := glueCIso_proj _ _ _ hp

end Iso

end GWMemoir.General
