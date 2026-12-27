import SFT.Building.PiecesEmbedding
import SFT.Building.MultiGlue
import SFT.Building.NaturalPull
import SFT.Building.StraightenSplitEnds

/-!
# Decomposition of glued surfaces, 4: a noded surface cut at some of its nodal pairs

Source: Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, 4 and 7.

* **`IsCut X Z κ`**: `κ : ⨆ Z_b → X` is a biholomorphic map from the disjoint union of finitely many connected noded surfaces, and nodal pairs of `Z_b` are nodal pairs of `X`. The other nodal pairs of
  `X` are cut. Each `κ|_{Z_b}` is an embedding in the sense of `NodedSurface.IsEmb`; for the domain of a building it is a `DomainPart` (`StraightenSplit.lean`).
* `IsCut.inner`: the nodal points of `X` which come from nodal points of the pieces.
* **`IsCut.exists_disks`**: the discs of `X` at the nodal points of the pieces.
* **`IsCut.exists_pullJ`**: an almost complex structure on `X` pulled back to the pieces.
* **`IsCut.isEndGluing_proj`**: the gluing of the pieces at their nodal pairs is a gluing in the sense of `IsEndGluing`, for the discs of `X`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric Function
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General SmallDiskStructure

noncomputable section

namespace SFT

open NodedSurface

variable {X : NodalSurface 0} {K : Type} [Finite K] {Z : K → NodalSurface 0}

/-- The inclusion of one surface into a disjoint union. -/
theorem isEmb_sigmaMk (b : K) : NodedSurface.IsEmb (X := NodedSurface.sigma Z) (Y := ofNodal (Z b)) (fun p => ⟨b, p⟩) where
  emb := IsOpenEmbedding.sigmaMk (σ := fun c => (Z c).S)
  smooth := contMDiff_sigmaMk (M := fun c => (Z c).S) (J₀ := 𝓘(ℝ, E2)) b
  inv y := by
    classical
    let g : (NodedSurface.sigma Z).S → (Z b).S := fun z => if h : z.1 = b then h ▸ z.2 else y
    have hg : ∀ z, g ⟨b, z⟩ = z := fun z => dif_pos rfl
    refine ⟨g, hg, (contMDiffAt_sigma_iff (M := fun c => (Z c).S) (i := b)).2 ?_⟩
    exact contMDiffAt_id.congr_of_eventuallyEq (Eventually.of_forall hg)
  holo y v := by
    have h : ∀ w, tm (ofNodal (Z b)) (NodedSurface.sigma Z) (fun p => ⟨b, p⟩) y w = w := fun w =>
      congrArg (fun L : E2 →L[ℝ] E2 => L w) (mfderiv_sigmaMk (M := fun c => (Z c).S) (J₀ := 𝓘(ℝ, E2)) b y)
    rw [h, h]; rfl

variable (X Z) in
/-- **The surface `X` is cut at some of its nodal pairs into the surfaces `Z_b`.** -/
structure IsCut (κ : (NodedSurface.sigma Z).S → X.S) : Prop where
  emb : NodedSurface.IsEmb (X := ofNodal X) (Y := NodedSurface.sigma Z) κ
  surj : Surjective κ
  nodes : ∀ x y, s(x, y) ∈ (NodedSurface.sigma Z).nodes → s(κ x, κ y) ∈ X.nodes

namespace IsCut

variable {κ : (NodedSurface.sigma Z).S → X.S} (hκ : IsCut X Z κ)
include hκ

/-- The restriction to one surface. -/
theorem isEmb (b : K) : NodedSurface.IsEmb (X := ofNodal X) (Y := ofNodal (Z b)) (fun p => κ ⟨b, p⟩) := hκ.emb.comp (isEmb_sigmaMk b)

theorem nodal {b : K} (x : nodalPts (Z b)) : s(κ ⟨b, x.1⟩, κ ⟨b, (partner x).1⟩) ∈ X.nodes := hκ.nodes _ _ (mem_nodes_sigma.2 ⟨b, x, rfl, rfl⟩)

/-- The nodal point of `X` which comes from a nodal point of a piece. -/
def pt (b : K) (x : nodalPts (Z b)) : nodalPts X := ⟨κ ⟨b, x.1⟩, (mem_nodalPts_of_mem_nodes (hκ.nodal x)).1⟩

theorem pt_partner (b : K) (x : nodalPts (Z b)) : hκ.pt b (partner x) = partner (hκ.pt b x) := mem_nodes_iff.1 (hκ.nodal x)

theorem pt_injective {b b' : K} {x : nodalPts (Z b)} {x' : nodalPts (Z b')} (h : hκ.pt b x = hκ.pt b' x') : (⟨b, x.1⟩ : (NodedSurface.sigma Z).S) = ⟨b', x'.1⟩ :=
  hκ.emb.injective (congrArg Subtype.val h)

omit hκ in
variable (κ) in
/-- The nodal points of `X` which come from the pieces. The nodal pairs at the other points are cut. -/
def inner (_ : IsCut X Z κ) : Set (nodalPts X) := {x | ∃ z ∈ (NodedSurface.sigma Z).nodalPts, κ z = x.1}

theorem mem_inner {x : nodalPts X} : x ∈ inner κ hκ ↔ ∃ b y, x = hκ.pt b y := by
  constructor
  · rintro ⟨⟨b, z⟩, hz, h⟩
    exact ⟨b, ⟨z, nodal_piece.1 hz⟩, Subtype.ext h.symm⟩
  · rintro ⟨b, y, rfl⟩
    exact ⟨⟨b, y.1⟩, nodal_piece.2 y.2, rfl⟩

theorem partner_mem_inner {x : nodalPts X} (hx : x ∈ inner κ hκ) : partner x ∈ inner κ hκ := by
  obtain ⟨b, y, rfl⟩ := hκ.mem_inner.1 hx
  exact hκ.mem_inner.2 ⟨b, partner y, (hκ.pt_partner b y).symm⟩

/-- **The discs of `X` at the nodal points of the pieces.** -/
theorem exists_disks (𝒟 : SmallDiskStructure X) : ∃ 𝒟' : MultiDisks Z, ∀ b x, (∀ p, (𝒟' b).chart x p = 𝒟.chart (hκ.pt b x) (κ ⟨b, p⟩)) ∧
    (∀ p, p ∈ ((𝒟' b).chart x).source ↔ κ ⟨b, p⟩ ∈ (𝒟.chart (hκ.pt b x)).source) ∧ ∀ w : ℂ, ‖w‖ ≤ 1 → κ ⟨b, (𝒟' b).pt x w⟩ = 𝒟.pt (hκ.pt b x) w := by
  have h1 : ∀ (b : K) (x : nodalPts (Z b)), ∃ φ : OpenPartialHomeomorph (Z b).S ℂ, (ofNodal (Z b)).IsHolChart φ x.1 ∧ (∀ z, φ z = 𝒟.chart (hκ.pt b x) (κ ⟨b, z⟩)) ∧
      (∀ z, z ∈ φ.source ↔ κ ⟨b, z⟩ ∈ (𝒟.chart (hκ.pt b x)).source) ∧
      ∀ w ∈ (𝒟.chart (hκ.pt b x)).target, (𝒟.chart (hκ.pt b x)).symm w ∈ range (fun p => κ ⟨b, p⟩) → w ∈ φ.target ∧ κ ⟨b, φ.symm w⟩ = (𝒟.chart (hκ.pt b x)).symm w :=
    fun b x => (hκ.isEmb b).exists_pull (y := x.1) (φ' := 𝒟.chart (hκ.pt b x)) (𝒟.isHolChart (hκ.pt b x))
  choose φ a1 a2 a3 a4 using h1
  have hr : ∀ (b : K) (x : nodalPts (Z b)) (w : ℂ), ‖w‖ ≤ 1 → w ∈ (φ b x).target ∧ κ ⟨b, (φ b x).symm w⟩ = 𝒟.pt (hκ.pt b x) w := fun b x w hw => by
    refine a4 b x w (𝒟.target _ (mem_closedBall_zero_iff.2 hw)) ?_
    have h2 : 𝒟.cdisk (hκ.pt b x) 1 ⊆ range (fun p => κ ⟨b, p⟩) :=
      (𝒟.isPreconnected_cdisk (hκ.pt b x)).subset_isClopen (hκ.isEmb b).isClopen_range ⟨_, 𝒟.self_mem_cdisk _ zero_le_one, ⟨x.1, rfl⟩⟩
    exact h2 (pt_mem_cdisk hw hw)
  refine ⟨fun b =>
    { chart := φ b
      hol := fun x => p1jc_holChart (X := Z b) (a1 b x)
      mem := fun x => (a1 b x).1
      zero := fun x => (a1 b x).2.1
      target := fun x w hw => (hr b x w (mem_closedBall_zero_iff.1 hw)).1
      disjoint := fun x y hxy => ?_
      marked := fun x i => i.elim0 }, fun b x => ⟨a2 b x, a3 b x, fun w hw => (hr b x w hw).2⟩⟩
  rw [disjoint_left]
  rintro p ⟨w, hw, rfl⟩ ⟨w', hw', h⟩
  have e1 := (hr b x w (mem_closedBall_zero_iff.1 hw)).2
  have e2 := (hr b y w' (mem_closedBall_zero_iff.1 hw')).2
  refine disjoint_left.1 (𝒟.disjoint (hκ.pt b x) (hκ.pt b y) fun h => hxy (Subtype.ext (sigma_mk_injective (β := fun c => (Z c).S) (hκ.pt_injective h)))) ⟨w, hw, rfl⟩ ⟨w', hw', ?_⟩
  exact e2.symm.trans ((congrArg (fun p => κ ⟨b, p⟩) h).trans e1)

/-- **An almost complex structure pulled back to the pieces.** -/
theorem exists_pullJ (k : AlmostComplexStructure E2 X.S) : ∃ k' : ∀ b, AlmostComplexStructure E2 (Z b).S, ∀ b p, Intertwines (k' b) k (fun p => κ ⟨b, p⟩) p := by
  have key : ∀ b, ∃ k' : AlmostComplexStructure E2 (Z b).S, ∀ p, Intertwines k' k (fun p => κ ⟨b, p⟩) p := fun b => by
    classical
    have hE := hκ.isEmb b
    set f : (Z b).S → X.S := fun p => κ ⟨b, p⟩ with hf
    rcases isEmpty_or_nonempty (Z b).S with h | h
    · exact ⟨(Z b).j, fun p => h.elim p⟩
    have : Nonempty (ofNodal (Z b)).S := h
    let g : X.S → (Z b).S := hE.emb.toOpenPartialHomeomorph.symm
    have hgf : ∀ p, g (f p) = p := fun p => hE.emb.toOpenPartialHomeomorph.left_inv (mem_univ p)
    have hg : ∀ p, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g (f p) := fun p => by
      obtain ⟨g', h1, h2⟩ := hE.inv p
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [hE.emb.isOpen_range.mem_nhds ⟨p, rfl⟩] with q hq
      obtain ⟨q, rfl⟩ := hq
      exact (hgf q).trans (h1 q).symm
    have hinv : ∀ p v, tf g (f p) (tf f p v) = v := fun p v => tf_inv_tf (hE.smooth p) (hg p) (Eventually.of_forall hgf) v
    have hsurj : ∀ p v, tf f p (tf g (f p) v) = v := fun p v => by
      obtain ⟨w, rfl⟩ := hE.tm_surjective p v
      exact congrArg (tf f p) (hinv p w)
    let k' : AlmostComplexStructure E2 (Z b).S :=
      { J := fun p => (tf g (f p)).comp ((show E2 →L[ℝ] E2 from k.J (f p)).comp (tf f p))
        sq := fun p => by
          ext1 v
          have h3 : ∀ v : E2, (show E2 →L[ℝ] E2 from k.J (f p)) ((show E2 →L[ℝ] E2 from k.J (f p)) v) = -v := fun v => congrArg (fun L : E2 →L[ℝ] E2 => L v) (k.sq (f p))
          change tf g (f p) ((show E2 →L[ℝ] E2 from k.J (f p)) (tf f p (tf g (f p) ((show E2 →L[ℝ] E2 from k.J (f p)) (tf f p v))))) = -v
          rw [hsurj, h3, map_neg, hinv]
        smooth := fun p => smoothFieldAt_conj (hE.smooth p) (hg p) (Eventually.of_forall hgf) (k.smooth (f p)) }
    refine ⟨k', fun p => ⟨tf f p, (hE.mdiff p).hasMFDerivAt, fun v => ?_⟩⟩
    exact hsurj p _
  choose k' h using key
  exact ⟨k', h⟩

/-- The pulled back structure is that of the pieces on the discs. -/
theorem agreesOn {𝒟 : SmallDiskStructure X} {𝒟' : MultiDisks Z} (h : ∀ b x, (∀ p, (𝒟' b).chart x p = 𝒟.chart (hκ.pt b x) (κ ⟨b, p⟩)) ∧
    (∀ p, p ∈ ((𝒟' b).chart x).source ↔ κ ⟨b, p⟩ ∈ (𝒟.chart (hκ.pt b x)).source) ∧ ∀ w : ℂ, ‖w‖ ≤ 1 → κ ⟨b, (𝒟' b).pt x w⟩ = 𝒟.pt (hκ.pt b x) w)
    {k : AlmostComplexStructure E2 X.S} (hk : 𝒟.AgreesOn k) {k' : ∀ b, AlmostComplexStructure E2 (Z b).S} (hk' : ∀ b p, Intertwines (k' b) k (fun p => κ ⟨b, p⟩) p) (b : K) : (𝒟' b).AgreesOn (k' b) := by
  intro x p hp
  have h1 : κ ⟨b, p⟩ ∈ 𝒟.cdisk (hκ.pt b x) 1 := ⟨((h b x).2.1 p).1 hp.1, by rw [← (h b x).1]; exact hp.2⟩
  have hE := hκ.isEmb b
  have h2 : Intertwines (Z b).j X.j (fun p => κ ⟨b, p⟩) p := ⟨_, (hE.mdiff p).hasMFDerivAt, hE.holo p⟩
  have h3 : Intertwines (k' b) X.j (fun p => κ ⟨b, p⟩) p := (hk' b p).congr_target (hk _ _ h1).symm
  exact h3.unique h2 ⟨_, (hE.mdiff p).hasMFDerivAt, hE.tm_injective p⟩

end IsCut

/-! ## The gluing of the pieces -/

variable (𝒟 : SmallDiskStructure X) {κ : (NodedSurface.sigma Z).S → X.S} (hκ : IsCut X Z κ)

/-- The discs `|z_x| < 1` at the nodal points `x` of `X`, with coordinates `h_x`, on the pieces. -/
def cutDiscs (κ : (NodedSurface.sigma Z).S → X.S) (h : nodalPts X → X.S → ℂ) : EndDiscs (NodedSurface.sigma Z).S (nodalPts X) := ⟨fun x => κ ⁻¹' 𝒟.disk x 1, fun x p => h x (κ p)⟩

/-- All nodal pairs of `X`, with constants `c`. -/
def nodalPairs (X : NodalSurface 0) (c : X.nodes → ℂ) : EndPairs (nodalPts X) := ⟨univ, partner, fun x => c (nodeOf x)⟩

theorem isPairing_nodal {c : X.nodes → ℂ} {r : ℝ} (hc : ∀ e, ‖c e‖ < r ^ 2) : (nodalPairs X c).IsPairing r :=
  ⟨fun _ _ => mem_univ _, fun x _ => partner_partner x, fun x _ => partner_ne x, fun x _ => congrArg c (nodeOf_partner x), fun x _ => hc _⟩

variable {𝒟}

include hκ in
/-- **The gluing of the pieces at their nodal pairs** with the coordinates `z_x` is a gluing at the ends `inner κ`. -/
theorem IsCut.isEndGluing_proj {h : nodalPts X → X.S → ℂ} (hh : ∀ x ∈ IsCut.inner κ hκ, ∀ p ∈ 𝒟.disk x 1, h x p = 𝒟.chart x p) {𝒟' : MultiDisks Z}
    (h' : ∀ b x, (∀ p, (𝒟' b).chart x p = 𝒟.chart (hκ.pt b x) (κ ⟨b, p⟩)) ∧
      (∀ p, p ∈ ((𝒟' b).chart x).source ↔ κ ⟨b, p⟩ ∈ (𝒟.chart (hκ.pt b x)).source) ∧ ∀ w : ℂ, ‖w‖ ≤ 1 → κ ⟨b, (𝒟' b).pt x w⟩ = 𝒟.pt (hκ.pt b x) w)
    {c : X.nodes → ℂ} (hc : ∀ e, ‖c e‖ < 1) {a : MultiPar Z} (ha : ∀ b x, (a b).at' x = c (nodeOf (hκ.pt b x))) {k' : ∀ b, AlmostComplexStructure E2 (Z b).S} (hk : ∀ b, (𝒟' b).AgreesOn (k' b)) :
    IsEndGluing 1 univ (cutDiscs 𝒟 κ h) ((nodalPairs X c).only (IsCut.inner κ hκ)) (𝒟'.proj a hk) univ := by
  have hdisk : ∀ b x p, (p ∈ (𝒟' b).disk x 1 ↔ κ ⟨b, p⟩ ∈ 𝒟.disk (hκ.pt b x) 1) := fun b x p => by
    refine and_congr ((h' b x).2.1 p) ?_
    rw [(h' b x).1]
  -- a point of a disc at a nodal point of a piece lies on this piece
  have hon : ∀ (b : K) (x : nodalPts (Z b)) (p : (NodedSurface.sigma Z).S), κ p ∈ 𝒟.disk (hκ.pt b x) 1 → ∃ q : (Z b).S, p = ⟨b, q⟩ := fun b x p hp => by
    refine ⟨(𝒟' b).pt x (𝒟.chart (hκ.pt b x) (κ p)), hκ.emb.injective ?_⟩
    exact ((h' b x).2.2 _ hp.2.le).trans (pt_chart hp.1) |>.symm
  have hdom : ((nodalPairs X c).only (IsCut.inner κ hκ)).dom (cutDiscs 𝒟 κ h) 1 univ = 𝒟'.dom a := by
    ext ⟨b, p⟩
    constructor
    · rintro ⟨-, h1⟩ x hx hp
      have h2 : p ∈ (𝒟' b).disk x 1 := ⟨hp.1, hp.2.trans_lt ((a b).norm_lt x)⟩
      have h3 := (hdisk b x p).1 h2
      have h4 := h1 (hκ.pt b x) (hκ.mem_inner.2 ⟨b, x, rfl⟩) (by rw [ha] at hx; exact hx) h3
      change ‖c (nodeOf (hκ.pt b x))‖ < 1 * ‖h (hκ.pt b x) (κ ⟨b, p⟩)‖ at h4
      rw [one_mul, hh _ (hκ.mem_inner.2 ⟨b, x, rfl⟩) _ h3, ← (h' b x).1, ← ha] at h4
      exact absurd hp.2 (not_le.2 h4)
    · refine fun h1 => ⟨mem_univ _, fun x hx hc0 hp => ?_⟩
      obtain ⟨b', x, rfl⟩ := hκ.mem_inner.1 hx
      obtain ⟨q, hq⟩ := hon b' x _ hp
      obtain rfl : b = b' := congrArg Sigma.fst hq
      have h3 := h1 x (by rw [ha]; exact hc0)
      change ‖c (nodeOf (hκ.pt b x))‖ < 1 * ‖h (hκ.pt b x) (κ ⟨b, p⟩)‖
      rw [one_mul, hh _ hx _ hp, ← (h' b x).1, ← ha]
      exact not_le.1 fun h4 => h3 ⟨((hdisk b x p).2 hp).1, h4⟩
  have hsub : IsCut.inner κ hκ ⊆ univ := subset_univ _
  refine ⟨⟨fun _ _ => subset_univ _, fun x hx p hp => ?_, fun x hx z hz => ?_, fun x hx p hp q hq e => ?_, fun _ _ _ _ p hp hq => eq_of_mem (disk_subset_cdisk _ _ hp) (disk_subset_cdisk _ _ hq)⟩,
    ⟨fun x hx => hκ.partner_mem_inner hx, fun x _ => partner_partner x, fun x _ => partner_ne x, fun x _ => congrArg c (nodeOf_partner x), fun x _ => by rw [one_pow]; exact hc _⟩,
    fun ζ => ⟨fun _ => ?_, fun _ => mem_univ _⟩, fun p hp q hq => ?_⟩
  · exact (congrArg norm (hh x hx _ hp)).trans_lt hp.2
  · obtain ⟨b, y, rfl⟩ := hκ.mem_inner.1 hx
    have h1 := (h' b y).2.2 z hz.le
    have h2 : κ ⟨b, (𝒟' b).pt y z⟩ ∈ 𝒟.disk (hκ.pt b y) 1 := by rw [h1]; exact pt_mem_disk hz.le hz
    refine ⟨⟨b, (𝒟' b).pt y z⟩, h2, (hh _ hx _ h2).trans ?_⟩
    rw [h1, chart_pt hz.le]
  · have e1 : h x (κ p) = h x (κ q) := e
    rw [hh x hx _ hp, hh x hx _ hq] at e1
    exact hκ.emb.injective ((𝒟.chart x).injOn hp.1 hq.1 e1)
  · obtain ⟨p, hp, h1⟩ := MultiDisks.exists_rep hk ζ
    exact ⟨p, by rw [hdom]; exact hp, h1⟩
  · rw [hdom] at hp hq
    refine (MultiDisks.proj_eq_iff hk hp hq).trans (or_congr_right ⟨?_, ?_⟩)
    · rintro ⟨b, x, p, q, rfl, rfl, r1, r2, r3, r4⟩
      have s2 := (hdisk b x p).1 r2
      have s3 := (hdisk b (partner x) q).1 r3
      have hx := hκ.mem_inner.2 ⟨b, x, rfl⟩
      have e2 : h (hκ.pt b x) (κ ⟨b, p⟩) = (𝒟' b).chart x p := (hh _ hx _ s2).trans ((h' b x).1 p).symm
      have e3 : h (hκ.pt b (partner x)) (κ ⟨b, q⟩) = (𝒟' b).chart (partner x) q := (hh _ (hκ.mem_inner.2 ⟨b, _, rfl⟩) _ s3).trans ((h' b _).1 q).symm
      refine ⟨hκ.pt b x, hx, ?_⟩
      have hp' : partner (hκ.pt b x) = hκ.pt b (partner x) := (hκ.pt_partner b x).symm
      unfold EndPairs.Rel
      change c _ ≠ 0 ∧ (κ ⟨b, p⟩ ∈ 𝒟.disk _ 1 ∧ ‖h _ (κ ⟨b, p⟩)‖ < 1) ∧ (κ ⟨b, q⟩ ∈ 𝒟.disk (partner (hκ.pt b x)) 1 ∧ ‖h (partner (hκ.pt b x)) (κ ⟨b, q⟩)‖ < 1) ∧
        h _ (κ ⟨b, p⟩) * h (partner (hκ.pt b x)) (κ ⟨b, q⟩) = c _
      rw [hp', e2, e3, ← ha]
      exact ⟨r1, ⟨s2, r2.2⟩, ⟨s3, r3.2⟩, r4⟩
    · rintro ⟨x, hx, r1, ⟨r2, r2'⟩, ⟨r3, r3'⟩, r4⟩
      obtain ⟨b, x, rfl⟩ := hκ.mem_inner.1 hx
      have hp' : partner (hκ.pt b x) = hκ.pt b (partner x) := (hκ.pt_partner b x).symm
      change κ p ∈ 𝒟.disk _ 1 at r2
      change κ q ∈ 𝒟.disk (partner (hκ.pt b x)) 1 at r3
      change h _ (κ p) * h (partner (hκ.pt b x)) (κ q) = c _ at r4
      rw [hp'] at r3 r4
      obtain ⟨p, rfl⟩ := hon b x _ r2
      obtain ⟨q, rfl⟩ := hon b _ _ r3
      rw [hh _ hx _ r2, hh _ (hκ.mem_inner.2 ⟨b, _, rfl⟩) _ r3, ← (h' b x).1, ← (h' b _).1, ← ha] at r4
      exact ⟨b, x, p, q, rfl, rfl, by rw [ha]; exact r1, (hdisk b x p).2 r2, (hdisk b _ q).2 r3, r4⟩

end SFT
