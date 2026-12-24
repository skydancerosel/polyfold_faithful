import GWMemoir.General.HolAtlas
import GWMemoir.Gluing

/-!
# Small disk structures and gluing parameters

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, Definition 2.3 and
pp. 12–14, for an arbitrary noded Riemann surface `X = (S, j, M, D)` with all its nodal pairs.

* **Nodal pairs.** `nodeOf x` is the nodal pair of a nodal point `x`, `partner x` the other point
  of the pair; `partner` is a fixed-point-free involution of `nodalPts X`
  (`partner_partner`, `partner_ne`), and `s(x, y) ∈ D ↔ y = partner x` (`mem_nodes_iff`).
* **`SmallDiskStructure X`** (Definition 2.3): a holomorphic coordinate `𝒟.chart x` at every nodal
  point `x`, whose image contains the closed unit disc, such that the closed discs
  `D_x = 𝒟.cdisk x 1` are pairwise disjoint and disjoint from the marked points.  The memoir's
  biholomorphic map `h̄_x : {|w| ≤ 1} → D_x` is `𝒟.pt x`.  The data `chart, hol, mem, zero, target`
  have the shape of the fields `neck, …` of `HolAtlas`.  The invariance under the automorphism
  group is a separate condition, treated in `GWMemoir.General.DiskSymmetry`; existence is proved in
  `GWMemoir.General.DiskStructureExists`.  `SmallDiskStructure.restrict` makes the domains of the
  coordinates smaller without changing the discs.
* **Gluing parameters.** `GluingPar X`: the parameters `a : D → ℂ`, `|a| < 1/2`;
  `PlumbingPar X`: families of complex numbers `c : D → ℂ`, `|c| < 1`.  The gluing with parameter
  `c` identifies `p ∈ D_x` with `q ∈ D_y` when `z_x(p) z_y(q) = c`.
* **The gluing rule** (pp. 13–14): in positive polar coordinates `z = e^{-2π(s + it)}` at `x` and
  negative ones `w = e^{2π(s' + it')}` at `y` the identification `s = s' + R`, `t = t' + ϑ` (mod 1)
  is `z w = c(a)`, `c(a) = e^{-2π(R + iϑ)}`, `R = φ(|a|)`, `a = |a| e^{-2πiϑ}`
  (**`gluing_rule_iff`**).  This equation is symmetric in the two points of the pair, so no order
  of the pair has to be chosen.
* `gluingConst a = c(a)` for the exponential profile and `c(0) = 0`: `norm_gluingConst_lt`,
  `gluingConst_eq_zero_iff`, `gluingConst_mul` (equivariance under rotations), `gluingConst_inj`,
  `continuous_gluingConst`; for the logarithmic profile `c(a) = a` (`gluingConstOf_log`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

open Neck

variable {m : ℕ} {X : NodalSurface m}

/-! ## 1. Nodal pairs -/

/-- The nodal pair which contains the nodal point `x`. -/
def nodeOf (x : nodalPts X) : X.nodes := ⟨x.2.choose, x.2.choose_spec.1⟩

lemma mem_nodeOf (x : nodalPts X) : x.1 ∈ (nodeOf x).1 := x.2.choose_spec.2

/-- The nodal pair of a nodal point is unique. -/
lemma eq_nodeOf {x : nodalPts X} {p : Sym2 X.S} (hp : p ∈ X.nodes) (hx : x.1 ∈ p) :
    p = (nodeOf x).1 := X.disjoint p hp _ (nodeOf x).2 x.1 hx (mem_nodeOf x)

/-- **The other point of the nodal pair** of `x`. -/
def partner (x : nodalPts X) : nodalPts X :=
  ⟨Sym2.Mem.other (mem_nodeOf x), (nodeOf x).1, (nodeOf x).2, Sym2.other_mem _⟩

lemma nodeOf_eq (x : nodalPts X) : (nodeOf x).1 = s(x.1, (partner x).1) :=
  (Sym2.other_spec (mem_nodeOf x)).symm

lemma pair_mem (x : nodalPts X) : s(x.1, (partner x).1) ∈ X.nodes := by
  rw [← nodeOf_eq]; exact (nodeOf x).2

@[simp] lemma nodeOf_partner (x : nodalPts X) : nodeOf (partner x) = nodeOf x :=
  Subtype.ext (eq_nodeOf (nodeOf x).2 (by rw [nodeOf_eq]; exact Sym2.mem_mk_right _ _)).symm

lemma partner_ne (x : nodalPts X) : partner x ≠ x := fun h => by
  refine X.not_diag _ (pair_mem x) ?_
  rw [h]; exact Sym2.mk_isDiag_iff.2 rfl

/-- `s(x, y)` is a nodal pair exactly when `y` is the partner of `x`. -/
lemma mem_nodes_iff {x y : nodalPts X} : s(x.1, y.1) ∈ X.nodes ↔ y = partner x := by
  constructor
  · intro h
    have h1 := (eq_nodeOf (x := x) h (Sym2.mem_mk_left _ _)).trans (nodeOf_eq x)
    exact Subtype.ext (Sym2.congr_right.1 h1)
  · rintro rfl; exact pair_mem x

@[simp] lemma partner_partner (x : nodalPts X) : partner (partner x) = x := by
  refine (mem_nodes_iff.1 ?_).symm
  rw [Sym2.eq_swap]; exact pair_mem x

lemma partner_injective : Injective (partner (X := X)) := fun x y h => by
  rw [← partner_partner x, h, partner_partner]

/-- The two points of a nodal pair, as nodal points. -/
lemma mem_nodalPts_of_mem_nodes {x y : X.S} (h : s(x, y) ∈ X.nodes) :
    x ∈ nodalPts X ∧ y ∈ nodalPts X :=
  ⟨⟨_, h, Sym2.mem_mk_left _ _⟩, ⟨_, h, Sym2.mem_mk_right _ _⟩⟩

lemma exists_nodeOf (p : X.nodes) : ∃ x : nodalPts X, nodeOf x = p := by
  obtain ⟨p, hp⟩ := p
  induction p using Sym2.inductionOn with
  | _ a b =>
    exact ⟨⟨a, (mem_nodalPts_of_mem_nodes hp).1⟩,
      Subtype.ext (eq_nodeOf hp (Sym2.mem_mk_left _ _)).symm⟩

lemma nodeOf_eq_iff {x y : nodalPts X} : nodeOf x = nodeOf y ↔ y = x ∨ y = partner x := by
  constructor
  · intro h
    have h1 := mem_nodeOf y
    rw [← h, nodeOf_eq, Sym2.mem_iff] at h1
    exact h1.imp Subtype.ext Subtype.ext
  · rintro (rfl | rfl)
    · rfl
    · exact (nodeOf_partner x).symm

instance : Finite X.nodes := X.finite_nodes.to_subtype

instance : Fintype X.nodes := Fintype.ofFinite _

lemma marked_not_mem_nodalPts (i : Fin m) : X.marked i ∉ nodalPts X := by
  rintro ⟨p, hp, h⟩; exact X.marked_not_nodal i p hp h

/-! ## 2. Holomorphic charts -/

/-- The differential of a holomorphic chart is injective. -/
lemma areaMD_injective {φ : OpenPartialHomeomorph X.S ℂ} (h : P1soHolChart X φ) {y : X.S}
    (hy : y ∈ φ.source) : Injective (X.areaMD φ y) := by
  have h1 := (h.smooth y hy).mdifferentiableAt (by simp)
  have h2 := (h.smooth_symm _ (φ.map_source hy)).mdifferentiableAt (by simp)
  have h3 := mfderiv_comp y h2 h1
  have h4 : (φ.symm ∘ φ) =ᶠ[𝓝 y] id := by
    filter_upwards [φ.open_source.mem_nhds hy] with r hr using φ.left_inv hr
  rw [h4.mfderiv_eq, mfderiv_id] at h3
  intro v w hvw
  have e1 := congrArg (fun L => L v) h3
  have e2 := congrArg (fun L => L w) h3
  refine e1.trans (Eq.trans ?_ e2.symm)
  exact congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm (φ y)) hvw

/-! ## 3. Small disk structures -/

variable (X) in
/-- **A small disk structure** (Memoir Definition 2.3): holomorphic coordinates `chart x` at the
nodal points, whose images contain the closed unit disc, with pairwise disjoint closed discs
`D_x = {|z_x| ≤ 1}` which contain no marked point. -/
structure SmallDiskStructure where
  /-- The holomorphic coordinate `z_x` at the nodal point `x`. -/
  chart : nodalPts X → OpenPartialHomeomorph X.S ℂ
  hol : ∀ x, P1soHolChart X (chart x)
  mem : ∀ x : nodalPts X, x.1 ∈ (chart x).source
  zero : ∀ x : nodalPts X, chart x x.1 = 0
  target : ∀ x, closedBall 0 1 ⊆ (chart x).target
  disjoint : ∀ x y, x ≠ y → Disjoint ((chart x).symm '' closedBall 0 1)
    ((chart y).symm '' closedBall 0 1)
  marked : ∀ x i, X.marked i ∉ (chart x).symm '' closedBall 0 1

namespace SmallDiskStructure

variable (𝒟 : SmallDiskStructure X)

/-- The biholomorphic map `h̄_x : {|w| ≤ 1} → D_x` of the memoir. -/
def pt (x : nodalPts X) (z : ℂ) : X.S := (𝒟.chart x).symm z

/-- The open disc `{|z_x| < r}` at the nodal point `x`. -/
def disk (x : nodalPts X) (r : ℝ) : Set X.S := {p | p ∈ (𝒟.chart x).source ∧ ‖𝒟.chart x p‖ < r}

/-- The closed disc `{|z_x| ≤ r}` at the nodal point `x`; `D_x` is `𝒟.cdisk x 1`. -/
def cdisk (x : nodalPts X) (r : ℝ) : Set X.S := {p | p ∈ (𝒟.chart x).source ∧ ‖𝒟.chart x p‖ ≤ r}

variable {𝒟}
variable {x y : nodalPts X} {p q : X.S} {r r' : ℝ} {z : ℂ}

lemma isHolChart (x : nodalPts X) : X.IsHolChart (𝒟.chart x) x.1 :=
  (𝒟.hol x).isHolChart (𝒟.mem x) (𝒟.zero x)

lemma mem_target (hz : ‖z‖ ≤ 1) : z ∈ (𝒟.chart x).target :=
  𝒟.target x (by simpa using hz)

lemma pt_mem_source (hz : ‖z‖ ≤ 1) : 𝒟.pt x z ∈ (𝒟.chart x).source :=
  (𝒟.chart x).map_target (mem_target hz)

@[simp] lemma chart_pt (hz : ‖z‖ ≤ 1) : 𝒟.chart x (𝒟.pt x z) = z :=
  (𝒟.chart x).right_inv (mem_target hz)

lemma pt_chart (hp : p ∈ (𝒟.chart x).source) : 𝒟.pt x (𝒟.chart x p) = p :=
  (𝒟.chart x).left_inv hp

@[simp] lemma pt_zero (x : nodalPts X) : 𝒟.pt x 0 = x.1 := by
  rw [← 𝒟.zero x]; exact pt_chart (𝒟.mem x)

lemma pt_mem_cdisk (hz : ‖z‖ ≤ 1) (hr : ‖z‖ ≤ r) : 𝒟.pt x z ∈ 𝒟.cdisk x r :=
  ⟨pt_mem_source hz, by rwa [chart_pt hz]⟩

lemma pt_mem_disk (hz : ‖z‖ ≤ 1) (hr : ‖z‖ < r) : 𝒟.pt x z ∈ 𝒟.disk x r :=
  ⟨pt_mem_source hz, by rwa [chart_pt hz]⟩

lemma disk_subset_cdisk (x : nodalPts X) (r : ℝ) : 𝒟.disk x r ⊆ 𝒟.cdisk x r :=
  fun _ h => ⟨h.1, h.2.le⟩

lemma cdisk_mono (h : r ≤ r') : 𝒟.cdisk x r ⊆ 𝒟.cdisk x r' := fun _ hp => ⟨hp.1, hp.2.trans h⟩

lemma disk_mono (h : r ≤ r') : 𝒟.disk x r ⊆ 𝒟.disk x r' := fun _ hp => ⟨hp.1, hp.2.trans_le h⟩

lemma cdisk_subset_disk (h : r < r') : 𝒟.cdisk x r ⊆ 𝒟.disk x r' :=
  fun _ hp => ⟨hp.1, hp.2.trans_lt h⟩

lemma cdisk_eq_image (hr : r ≤ 1) : 𝒟.cdisk x r = 𝒟.pt x '' closedBall 0 r := by
  ext p
  constructor
  · intro h
    exact ⟨𝒟.chart x p, by simpa using h.2, pt_chart h.1⟩
  · rintro ⟨z, hz, rfl⟩
    have hz' : ‖z‖ ≤ r := by simpa using hz
    exact pt_mem_cdisk (hz'.trans hr) hz'

/-- The nodal point lies in its disc. -/
lemma self_mem_disk (x : nodalPts X) (hr : 0 < r) : x.1 ∈ 𝒟.disk x r :=
  ⟨𝒟.mem x, by rw [𝒟.zero]; simpa using hr⟩

lemma self_mem_cdisk (x : nodalPts X) (hr : 0 ≤ r) : x.1 ∈ 𝒟.cdisk x r :=
  ⟨𝒟.mem x, by rw [𝒟.zero]; simpa using hr⟩

lemma isOpen_disk (x : nodalPts X) (r : ℝ) : IsOpen (𝒟.disk x r) := by
  have h := (𝒟.chart x).isOpen_inter_preimage (isOpen_ball (α := ℂ) (x := 0) (ε := r))
  convert h using 1
  ext p; simp [disk]

lemma continuousOn_pt (x : nodalPts X) : ContinuousOn (𝒟.pt x) (closedBall 0 1) :=
  (𝒟.chart x).continuousOn_symm.mono (𝒟.target x)

lemma isCompact_cdisk (x : nodalPts X) (hr : r ≤ 1) : IsCompact (𝒟.cdisk x r) := by
  rw [cdisk_eq_image hr]
  exact (isCompact_closedBall _ _).image_of_continuousOn
    ((continuousOn_pt x).mono (closedBall_subset_closedBall hr))

lemma isClosed_cdisk (x : nodalPts X) (hr : r ≤ 1) : IsClosed (𝒟.cdisk x r) :=
  (isCompact_cdisk x hr).isClosed

/-- **The discs are pairwise disjoint.** -/
lemma eq_of_mem (hx : p ∈ 𝒟.cdisk x 1) (hy : p ∈ 𝒟.cdisk y 1) : x = y := by
  by_contra h
  rw [cdisk_eq_image le_rfl] at hx hy
  exact Set.disjoint_left.1 (𝒟.disjoint x y h) hx hy

/-- A nodal point lies in no other disc. -/
lemma eq_of_nodal_mem (h : y.1 ∈ 𝒟.cdisk x 1) : y = x :=
  eq_of_mem (self_mem_cdisk y zero_le_one) h

lemma marked_not_mem (x : nodalPts X) (i : Fin m) : X.marked i ∉ 𝒟.cdisk x 1 := by
  rw [cdisk_eq_image le_rfl]; exact 𝒟.marked x i

lemma chart_injOn (x : nodalPts X) (hp : p ∈ (𝒟.chart x).source) (hq : q ∈ (𝒟.chart x).source)
    (h : 𝒟.chart x p = 𝒟.chart x q) : p = q := (𝒟.chart x).injOn hp hq h

lemma contMDiffAt_chart (hp : p ∈ (𝒟.chart x).source) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ (𝒟.chart x) p := (𝒟.hol x).smooth p hp

lemma contMDiffAt_pt (hz : ‖z‖ ≤ 1) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ (𝒟.pt x) z :=
  (𝒟.hol x).smooth_symm z (mem_target hz)

/-- The differential of the parametrization of a disc. -/
def dpt (𝒟 : SmallDiskStructure X) (x : nodalPts X) (z : ℂ) : ℂ →L[ℝ] E2 :=
  mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (𝒟.pt x) z

lemma areaMD_dpt (hz : ‖z‖ ≤ 1) (v : ℂ) :
    X.areaMD (𝒟.chart x) (𝒟.pt x z) (𝒟.dpt x z v) = v := by
  have h1 := (contMDiffAt_chart (𝒟 := 𝒟) (pt_mem_source (x := x) hz)).mdifferentiableAt (by simp)
  have h2 := (contMDiffAt_pt (𝒟 := 𝒟) (x := x) hz).mdifferentiableAt (by simp)
  have h3 := mfderiv_comp z h1 h2
  have h4 : (𝒟.chart x ∘ 𝒟.pt x) =ᶠ[𝓝 z] id := by
    filter_upwards [(𝒟.chart x).open_target.mem_nhds (mem_target hz)] with r hr
      using (𝒟.chart x).right_inv hr
  rw [h4.mfderiv_eq, mfderiv_id] at h3
  exact (congrArg (fun L => L v) h3).symm

/-- **The parametrization `h̄_x` is holomorphic**: `Th̄_x ∘ i = j ∘ Th̄_x`. -/
lemma pt_holo (hz : ‖z‖ ≤ 1) (v : ℂ) :
    𝒟.dpt x z (Complex.I * v) = X.j.J (𝒟.pt x z) (𝒟.dpt x z v) := by
  refine areaMD_injective (𝒟.hol x) (pt_mem_source hz) ?_
  rw [(𝒟.hol x).holo _ (pt_mem_source hz), areaMD_dpt hz, areaMD_dpt hz]

variable (𝒟) in
/-- The union `|D|` of the closed discs. -/
def union : Set X.S := ⋃ x, 𝒟.cdisk x 1

lemma mem_union : p ∈ 𝒟.union ↔ ∃ x, p ∈ 𝒟.cdisk x 1 := mem_iUnion

lemma isClosed_union : IsClosed 𝒟.union := isClosed_iUnion_of_finite fun x =>
  isClosed_cdisk x le_rfl

/-- The preimage of a preconnected set of the coordinate disc is preconnected. -/
lemma isPreconnected_image_pt {s : Set ℂ} (hs : IsPreconnected s) (h : s ⊆ closedBall 0 1) :
    IsPreconnected (𝒟.pt x '' s) := hs.image _ ((continuousOn_pt x).mono h)

lemma isPreconnected_cdisk (x : nodalPts X) : IsPreconnected (𝒟.cdisk x 1) := by
  rw [cdisk_eq_image le_rfl]
  exact isPreconnected_image_pt (convex_closedBall _ _).isPreconnected le_rfl

/-- The positive polar coordinates `h_x(s, t) = h̄_x(e^{-2π(s + it)})` at `x`. -/
def pos (𝒟 : SmallDiskStructure X) (x : nodalPts X) (p : ℝ × ℝ) : X.S := 𝒟.pt x (expPolar p)

/-- The negative polar coordinates `h_y(s', t') = h̄_y(e^{2π(s' + it')})` at `y`. -/
def neg (𝒟 : SmallDiskStructure X) (y : nodalPts X) (p : ℝ × ℝ) : X.S := 𝒟.pt y (expPolar (-p))

lemma neg_eq_pos (y : nodalPts X) (p : ℝ × ℝ) : 𝒟.neg y p = 𝒟.pos y (-p) := rfl

lemma pos_eq_polar (x : nodalPts X) (p : ℝ × ℝ) : 𝒟.pos x p = X.polar (𝒟.chart x) p := rfl

/-! ### Smaller domains of the coordinates -/

lemma P1soHolChart_restrOpen {φ : OpenPartialHomeomorph X.S ℂ} (h : P1soHolChart X φ)
    {O : Set X.S} (hO : IsOpen O) : P1soHolChart X (φ.restrOpen O hO) where
  smooth y hy := h.smooth y (by rw [OpenPartialHomeomorph.restrOpen_source] at hy; exact hy.1)
  smooth_symm z hz := h.smooth_symm z hz.1
  holo y hy := h.holo y (by rw [OpenPartialHomeomorph.restrOpen_source] at hy; exact hy.1)

/-- **The same discs with smaller coordinate domains**: the coordinate at `x` restricted to an open
set `O x ⊇ D_x`. -/
def restrict (𝒟 : SmallDiskStructure X) (O : nodalPts X → Set X.S) (hO : ∀ x, IsOpen (O x))
    (h : ∀ x, 𝒟.cdisk x 1 ⊆ O x) : SmallDiskStructure X where
  chart x := (𝒟.chart x).restrOpen (O x) (hO x)
  hol x := P1soHolChart_restrOpen (𝒟.hol x) (hO x)
  mem x := by
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact ⟨𝒟.mem x, h x (self_mem_cdisk x zero_le_one)⟩
  zero := 𝒟.zero
  target x z hz := ⟨𝒟.target x hz, by
    have hz' : ‖z‖ ≤ 1 := by simpa using hz
    exact h x (pt_mem_cdisk hz' hz')⟩
  disjoint := 𝒟.disjoint
  marked := 𝒟.marked

variable {O : nodalPts X → Set X.S} {hO : ∀ x, IsOpen (O x)} {hs : ∀ x, 𝒟.cdisk x 1 ⊆ O x}

lemma restrict_source (x : nodalPts X) :
    ((𝒟.restrict O hO hs).chart x).source = (𝒟.chart x).source ∩ O x :=
  OpenPartialHomeomorph.restrOpen_source _ _ (hO x)

lemma restrict_chart (x : nodalPts X) (p : X.S) :
    (𝒟.restrict O hO hs).chart x p = 𝒟.chart x p := rfl

lemma restrict_pt (x : nodalPts X) (z : ℂ) : (𝒟.restrict O hO hs).pt x z = 𝒟.pt x z := rfl

/-- The closed discs do not change. -/
lemma restrict_cdisk (x : nodalPts X) {r : ℝ} (hr : r ≤ 1) :
    (𝒟.restrict O hO hs).cdisk x r = 𝒟.cdisk x r := by
  rw [cdisk_eq_image hr, cdisk_eq_image hr]; rfl

lemma restrict_union : (𝒟.restrict O hO hs).union = 𝒟.union :=
  iUnion_congr fun x => restrict_cdisk x le_rfl

end SmallDiskStructure

/-! ## 4. The gluing rule in disc coordinates -/

lemma norm_expPolar' (p : ℝ × ℝ) : ‖expPolar p‖ = Real.exp (-2 * Real.pi * p.1) := by
  rw [expPolar, Complex.norm_exp]; simp

lemma expPolar_ne_zero' (p : ℝ × ℝ) : expPolar p ≠ 0 := Complex.exp_ne_zero _

lemma expPolar_add (p q : ℝ × ℝ) : expPolar (p + q) = expPolar p * expPolar q := by
  rw [expPolar, expPolar, expPolar, ← Complex.exp_add]
  congr 1; simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring

@[simp] lemma expPolar_zero : expPolar 0 = 1 := by simp [expPolar]

lemma expPolar_neg (p : ℝ × ℝ) : expPolar (-p) = (expPolar p)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← expPolar_add, neg_add_cancel, expPolar_zero]

/-- `e^{-2π(s + it)} = e^{-2π(s' + it')}` iff `s = s'` and `t = t'` mod `1`. -/
lemma expPolar_eq_iff {p q : ℝ × ℝ} :
    expPolar p = expPolar q ↔ p.1 = q.1 ∧ ∃ n : ℤ, p.2 = q.2 + n := by
  have hpi := Real.pi_pos
  constructor
  · intro h
    have h1 : p.1 = q.1 := by
      have := congrArg norm h
      rw [norm_expPolar', norm_expPolar'] at this
      have := Real.exp_injective this
      nlinarith
    refine ⟨h1, ?_⟩
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    refine ⟨-n, ?_⟩
    have h2 := congrArg Complex.im hn
    simp at h2
    push_cast
    nlinarith
  · rintro ⟨h1, n, hn⟩
    rw [expPolar, expPolar, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-n, ?_⟩
    rw [h1, hn]; push_cast; ring

lemma exists_expPolar {z : ℂ} (hz : z ≠ 0) : ∃ p, expPolar p = z := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine ⟨((Complex.log z).re / (-2 * Real.pi), (Complex.log z).im / (-2 * Real.pi)), ?_⟩
  rw [expPolar]
  have : -2 * (Real.pi : ℂ) * ((((Complex.log z).re / (-2 * Real.pi) : ℝ) : ℂ) +
      (((Complex.log z).im / (-2 * Real.pi) : ℝ) : ℂ) * Complex.I) = Complex.log z := by
    push_cast
    field_simp
    linear_combination Complex.re_add_im (Complex.log z)
  simp only [this, Complex.exp_log hz]

/-- **The gluing rule of the memoir** (pp. 13–14).  With `z = e^{-2π(s + it)}` the positive
coordinate at `x` and `w = e^{2π(s' + it')}` the negative one at `y`, the points are identified,
`s = s' + R` and `t = t' + ϑ` (mod 1), exactly when `z w = e^{-2π(R + iϑ)}`. -/
theorem gluing_rule_iff (s t s' t' R ϑ : ℝ) :
    expPolar (s, t) * expPolar (-(s', t')) = expPolar (R, ϑ) ↔
      s = s' + R ∧ ∃ n : ℤ, t = t' + ϑ + n := by
  rw [← expPolar_add, expPolar_eq_iff]
  simp only [Prod.neg_mk, Prod.mk_add_mk]
  constructor
  · rintro ⟨h1, n, h2⟩; exact ⟨by linarith, n, by linarith⟩
  · rintro ⟨h1, n, h2⟩; exact ⟨by linarith, n, by linarith⟩

/-- The gluing constant `c(a) = e^{-2π(R + iϑ)}`, `R = φ(|a|)`, `a = |a| e^{-2πiϑ}`, of a gluing
profile `φ`; `c(0) = 0`. -/
def gluingConstOf (φ : ℝ → ℝ) (a : ℂ) : ℂ :=
  (Real.exp (-2 * Real.pi * φ ‖a‖) : ℂ) * (a / ‖a‖)

/-- **The gluing constant** of the exponential gluing profile. -/
def gluingConst (a : ℂ) : ℂ := gluingConstOf expProfile a

lemma div_norm_eq {a : ℂ} (ha : a ≠ 0) :
    a / ‖a‖ = Complex.exp (-2 * Real.pi * Complex.I * (glTwist a : ℂ)) := by
  have h : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 ha
  rw [div_eq_iff h, mul_comm]; exact glTwist_spec a

lemma gluingConstOf_eq (φ : ℝ → ℝ) {a : ℂ} (ha : a ≠ 0) :
    gluingConstOf φ a = expPolar (φ ‖a‖, glTwist a) := by
  rw [gluingConstOf, div_norm_eq ha, expPolar, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- `c(a) = e^{-2π(R + iϑ)}` with the gluing length `R` and the twist `ϑ` of `a`. -/
lemma gluingConst_eq {a : ℂ} (ha : a ≠ 0) : gluingConst a = expPolar (glLength a, glTwist a) :=
  gluingConstOf_eq _ ha

@[simp] lemma gluingConst_zero : gluingConst 0 = 0 := by simp [gluingConst, gluingConstOf]

lemma norm_gluingConst {a : ℂ} (ha : a ≠ 0) :
    ‖gluingConst a‖ = Real.exp (-2 * Real.pi * glLength a) := by
  rw [gluingConst_eq ha, norm_expPolar']

@[simp] lemma gluingConst_eq_zero_iff {a : ℂ} : gluingConst a = 0 ↔ a = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, gluingConst_zero]⟩
  by_contra ha
  rw [gluingConst_eq ha] at h
  exact expPolar_ne_zero' _ h

/-- The gluing length is positive for `0 < |a| < 1`. -/
lemma glLength_pos {a : ℂ} (h0 : a ≠ 0) (h : ‖a‖ < 1) : 0 < glLength a := by
  have h1 : 0 < ‖a‖ := norm_pos_iff.2 h0
  have h2 : 1 < ‖a‖⁻¹ := (one_lt_inv₀ h1).2 h
  have := Real.exp_lt_exp.2 h2
  unfold glLength expProfile; linarith

/-- `|c(a)| < 1` for `|a| < 1`. -/
lemma norm_gluingConst_lt {a : ℂ} (h : ‖a‖ < 1) : ‖gluingConst a‖ < 1 := by
  by_cases h0 : a = 0
  · simp [h0]
  · rw [norm_gluingConst h0, Real.exp_lt_one_iff]
    nlinarith [glLength_pos h0 h, Real.pi_pos]

/-- The gluing constant is equivariant under rotations. -/
lemma gluingConst_mul {u : ℂ} (hu : ‖u‖ = 1) (a : ℂ) :
    gluingConst (u * a) = u * gluingConst a := by
  simp only [gluingConst, gluingConstOf, norm_mul, hu, one_mul]; ring

/-- For the logarithmic gluing profile `φ(r) = -(1/2π) ln r` the gluing constant is `a`. -/
lemma gluingConstOf_log (a : ℂ) :
    gluingConstOf (fun r => -(1 / (2 * Real.pi)) * Real.log r) a = a := by
  by_cases ha : a = 0
  · simp [gluingConstOf, ha]
  have h : 0 < ‖a‖ := norm_pos_iff.2 ha
  have h1 : -2 * Real.pi * (-(1 / (2 * Real.pi)) * Real.log ‖a‖) = Real.log ‖a‖ := by
    field_simp
  rw [gluingConstOf, h1, Real.exp_log h, mul_div_cancel₀]
  exact_mod_cast h.ne'

lemma expProfile_strictAnti {r r' : ℝ} (h0 : 0 < r) (h : r < r') :
    expProfile r' < expProfile r := by
  have := Real.exp_lt_exp.2 (inv_strictAnti₀ h0 h)
  unfold expProfile; linarith

/-- The gluing constant determines the gluing parameter. -/
lemma gluingConst_inj : Injective gluingConst := by
  intro a b h
  by_cases ha : a = 0
  · rw [ha, gluingConst_zero] at h; rw [ha, gluingConst_eq_zero_iff.1 h.symm]
  by_cases hb : b = 0
  · rw [hb, gluingConst_zero] at h; exact absurd (gluingConst_eq_zero_iff.1 h) ha
  have hpi := Real.pi_pos
  have h1 : glLength a = glLength b := by
    have := congrArg norm h
    rw [norm_gluingConst ha, norm_gluingConst hb] at this
    have := Real.exp_injective this
    nlinarith
  have h2 : ‖a‖ = ‖b‖ := by
    rcases lt_trichotomy ‖a‖ ‖b‖ with h' | h' | h'
    · exact absurd h1 (expProfile_strictAnti (norm_pos_iff.2 ha) h').ne'
    · exact h'
    · exact absurd h1 (expProfile_strictAnti (norm_pos_iff.2 hb) h').ne
  have h3 : (Real.exp (-2 * Real.pi * expProfile ‖b‖) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.exp_pos _).ne'
  have h4 : (‖b‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hb
  rw [gluingConst, gluingConst, gluingConstOf, gluingConstOf, h2] at h
  exact (div_left_inj' h4).1 (mul_left_cancel₀ h3 h)

/-- The gluing constant depends continuously on the gluing parameter, also at `a = 0`. -/
lemma continuous_gluingConst : Continuous gluingConst := by
  rw [continuous_iff_continuousAt]
  intro a
  by_cases ha : a = 0
  · subst ha
    rw [ContinuousAt, gluingConst_zero, tendsto_zero_iff_norm_tendsto_zero]
    have h1 : ∀ b : ℂ, ‖gluingConst b‖ ≤ Real.exp (2 * Real.pi * Real.exp 1) * ‖b‖ := by
      intro b
      by_cases hb : b = 0
      · simp [hb]
      have hb' : 0 < ‖b‖ := norm_pos_iff.2 hb
      have hpi := Real.pi_gt_three
      have e1 : ‖b‖⁻¹ ≤ Real.exp ‖b‖⁻¹ := by linarith [Real.add_one_le_exp ‖b‖⁻¹]
      have e2 : Real.exp (-‖b‖⁻¹) ≤ ‖b‖ := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hb']; exact e1
      rw [norm_gluingConst hb, glLength, expProfile]
      calc Real.exp (-2 * Real.pi * (Real.exp ‖b‖⁻¹ - Real.exp 1))
          ≤ Real.exp (2 * Real.pi * Real.exp 1 + -‖b‖⁻¹) := by
            refine Real.exp_le_exp.2 ?_
            nlinarith [Real.exp_pos ‖b‖⁻¹, inv_pos.2 hb']
        _ ≤ _ := by
            rw [Real.exp_add]
            exact mul_le_mul_of_nonneg_left e2 (Real.exp_pos _).le
    refine squeeze_zero (fun _ => norm_nonneg _) h1 ?_
    have : Tendsto (fun b : ℂ => Real.exp (2 * Real.pi * Real.exp 1) * ‖b‖) (𝓝 0)
        (𝓝 (Real.exp (2 * Real.pi * Real.exp 1) * ‖(0 : ℂ)‖)) :=
      (continuous_const.mul continuous_norm).tendsto 0
    simpa using this
  · have hn : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
    have hn' : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast hn
    unfold gluingConst gluingConstOf expProfile
    fun_prop (disch := assumption)

/-! ## 5. Gluing parameters -/

variable (X) in
/-- **The plumbing parameters**: a complex number `c_{x,y}` of norm `< 1` for every nodal pair. -/
def PlumbingPar : Type := {c : X.nodes → ℂ // ∀ p, ‖c p‖ < 1}

variable (X) in
/-- **The gluing parameters** of the memoir: a complex number `a_{x,y}`, `|a_{x,y}| < 1/2`, for
every nodal pair. -/
def GluingPar : Type := {a : X.nodes → ℂ // ∀ p, ‖a p‖ < 1 / 2}

instance : TopologicalSpace (PlumbingPar X) := inferInstanceAs (TopologicalSpace (Subtype _))
instance : TopologicalSpace (GluingPar X) := inferInstanceAs (TopologicalSpace (Subtype _))

namespace PlumbingPar

/-- The parameter of the nodal pair of `x`. -/
def at' (c : PlumbingPar X) (x : nodalPts X) : ℂ := c.1 (nodeOf x)

variable (c : PlumbingPar X)

lemma norm_lt (x : nodalPts X) : ‖c.at' x‖ < 1 := c.2 _

@[simp] lemma at_partner (x : nodalPts X) : c.at' (partner x) = c.at' x := by
  rw [at', nodeOf_partner]; rfl

lemma at_eq {x y : nodalPts X} (h : s(x.1, y.1) ∈ X.nodes) : c.at' x = c.1 ⟨s(x.1, y.1), h⟩ :=
  congrArg c.1 (Subtype.ext (eq_nodeOf h (Sym2.mem_mk_left _ _)).symm)

lemma continuous_at' (x : nodalPts X) : Continuous fun c : PlumbingPar X => c.at' x :=
  (continuous_apply _).comp continuous_subtype_val

@[ext] lemma ext' {c c' : PlumbingPar X} (h : ∀ x, c.at' x = c'.at' x) : c = c' := by
  refine Subtype.ext (funext fun p => ?_)
  obtain ⟨x, rfl⟩ := exists_nodeOf p
  exact h x

instance : Zero (PlumbingPar X) := ⟨⟨fun _ => 0, fun _ => by simp⟩⟩

@[simp] lemma zero_at (x : nodalPts X) : (0 : PlumbingPar X).at' x = 0 := rfl

end PlumbingPar

namespace GluingPar

/-- The parameter of the nodal pair of `x`. -/
def at' (a : GluingPar X) (x : nodalPts X) : ℂ := a.1 (nodeOf x)

variable (a : GluingPar X)

lemma norm_lt (x : nodalPts X) : ‖a.at' x‖ < 1 / 2 := a.2 _

@[simp] lemma at_partner (x : nodalPts X) : a.at' (partner x) = a.at' x := by
  rw [at', nodeOf_partner]; rfl

@[ext] lemma ext' {a a' : GluingPar X} (h : ∀ x, a.at' x = a'.at' x) : a = a' := by
  refine Subtype.ext (funext fun p => ?_)
  obtain ⟨x, rfl⟩ := exists_nodeOf p
  exact h x

instance : Zero (GluingPar X) := ⟨⟨fun _ => 0, fun _ => by simp⟩⟩

@[simp] lemma zero_at (x : nodalPts X) : (0 : GluingPar X).at' x = 0 := rfl

/-- The plumbing parameter `c(a)` of a gluing parameter (exponential gluing profile). -/
def toPlumbing (a : GluingPar X) : PlumbingPar X :=
  ⟨fun p => gluingConst (a.1 p), fun p => norm_gluingConst_lt ((a.2 p).trans (by norm_num))⟩

@[simp] lemma toPlumbing_at (x : nodalPts X) : a.toPlumbing.at' x = gluingConst (a.at' x) := rfl

/-- The plumbing parameter of a glued pair is `e^{-2π(R + iϑ)}`, with the gluing length `R` and the
twist `ϑ` of the gluing parameter. -/
lemma toPlumbing_at_eq {x : nodalPts X} (h : a.at' x ≠ 0) :
    a.toPlumbing.at' x = expPolar (glLength (a.at' x), glTwist (a.at' x)) := gluingConst_eq h

lemma toPlumbing_at_eq_zero {x : nodalPts X} : a.toPlumbing.at' x = 0 ↔ a.at' x = 0 :=
  gluingConst_eq_zero_iff

@[simp] lemma toPlumbing_zero : (0 : GluingPar X).toPlumbing = 0 :=
  Subtype.ext (funext fun _ => gluingConst_zero)

lemma continuous_toPlumbing : Continuous (toPlumbing (X := X)) :=
  (continuous_pi fun p => continuous_gluingConst.comp
    ((continuous_apply p).comp continuous_subtype_val)).subtype_mk _

lemma toPlumbing_injective : Injective (toPlumbing (X := X)) := fun _ _ h =>
  Subtype.ext (funext fun p => gluingConst_inj (congrFun (congrArg Subtype.val h) p))

end GluingPar

end GWMemoir.General
