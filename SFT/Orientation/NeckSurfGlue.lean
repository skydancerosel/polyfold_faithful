import SFT.Orientation.NeckSurf
import SFT.Building.FormTransfer
import SFT.Orientation.EndExchangeMap

/-!
# A glued surface as a surface with necks

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §10.1 and §15; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §2.1 and §4.4.

Let `π : X ⊇ U → X'` be the projection to a glued surface: a holomorphic local diffeomorphism with `π(U) = X'`, which identifies the point `(R + s, t)` at one puncture of a pair with the point `(R - s, -t)` at the other one. Then `X'` is a surface with necks, obtained from `X`, for all bundles
and zero order terms which agree under `π` outside the middle of the necks.

* `NodedSurface.IsHolCover.contMDiffAt`, `NodedSurface.IsHolCover.domLoc`: `π` is smooth, and its inverse on an open set on which `π` is injective is a `DomLoc`.
* `NeckGlue`: the conditions on `π`; `NeckBdl`: the conditions on the bundles.
* **`NeckGlue.neckSurf`**: the resulting `NeckSurf`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold.CylinderSobolev SFT.Fredholm

noncomputable section

namespace SFT

/-! ## 1. The inverse of a projection -/

namespace NodedSurface.IsHolCover

variable {X X' : NodedSurface} {π : X.S → X'.S} {U : Set X.S} (h : NodedSurface.IsHolCover (X := X) (X' := X') π U)

include h in
/-- `π` is smooth. -/
theorem contMDiffAt {y : X.S} (hy : y ∈ U) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ π y := by
  obtain ⟨φ', hφ'⟩ := X'.exists_isHolChart (π y)
  obtain ⟨φ, h1, -, h3, h4, -⟩ := h.exists_pull_chart hy hφ'
  have e : φ'.symm ∘ φ =ᶠ[𝓝 y] π := by
    filter_upwards [φ.open_source.mem_nhds h1.1] with z hz
    change φ'.symm (φ z) = _
    rw [(h3 z hz).2, φ'.left_inv (h3 z hz).1]
  refine ContMDiffAt.congr_of_eventuallyEq ?_ e.symm
  exact ContMDiffAt.comp y (hφ'.smooth_symm _ (h4 _ (φ.map_source h1.1)).1) (h1.smooth y h1.1)

variable {O : Set X.S} (hO : IsOpen O) (hOU : O ⊆ U) (hi : InjOn π O)

/-- **The inverse of `π`** on an open set on which `π` is injective. -/
def inv [Nonempty X.S] : OpenPartialHomeomorph X'.S X.S :=
  (OpenPartialHomeomorph.ofContinuousOpenRestrict (hi.toPartialEquiv π O) (fun y hy => (h.contMDiffAt (hOU hy)).continuousAt.continuousWithinAt) (by
    intro V hV
    obtain ⟨V', hV', rfl⟩ := isOpen_induced_iff.1 hV
    have e : (hi.toPartialEquiv π O).source.domRestrict (hi.toPartialEquiv π O) '' (Subtype.val ⁻¹' V') = π '' (O ∩ V') := by
      ext x
      exact ⟨fun ⟨q, hq, e⟩ => ⟨q, ⟨q.2, hq⟩, e⟩, fun ⟨q, ⟨h1, h2⟩, e⟩ => ⟨⟨q, h1⟩, h2, e⟩⟩
    rw [e, isOpen_iff_mem_nhds]
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨g, hg, rfl⟩ := h.loc q (hOU hq.1)
    exact (g.map_nhds_eq hg) ▸ image_mem_map ((hO.inter hV').mem_nhds hq)) hO).symm

section Inv

variable [Nonempty X.S]

lemma inv_target : (h.inv hO hOU hi).target = O := rfl

lemma inv_source : (h.inv hO hOU hi).source = π '' O := rfl

lemma inv_symm (y : X.S) : (h.inv hO hOU hi).symm y = π y := rfl

lemma inv_proj {y : X.S} (hy : y ∈ O) : h.inv hO hOU hi (π y) = y := (h.inv hO hOU hi).right_inv hy

lemma inv_mem {y : X.S} (hy : y ∈ O) : π y ∈ (h.inv hO hOU hi).source := mem_image_of_mem _ hy

theorem inv_smooth {y : X.S} (hy : y ∈ O) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (h.inv hO hOU hi) (π y) := by
  obtain ⟨φ', hφ'⟩ := X'.exists_isHolChart (π y)
  obtain ⟨φ, h1, -, h3, h4, -⟩ := h.exists_pull_chart (hOU hy) hφ'
  have e1 : φ' (π y) = φ y := (h3 y h1.1).2.symm
  have t1 : Tendsto φ' (𝓝 (π y)) (𝓝 (φ y)) := e1 ▸ (φ'.continuousAt hφ'.1)
  have t2 : Tendsto (fun z => φ.symm (φ' z)) (𝓝 (π y)) (𝓝 y) := by
    have := (φ.continuousAt_symm (φ.map_source h1.1)).tendsto.comp t1
    rwa [φ.left_inv h1.1] at this
  have e : φ.symm ∘ φ' =ᶠ[𝓝 (π y)] h.inv hO hOU hi := by
    filter_upwards [φ'.open_source.mem_nhds hφ'.1, t1.eventually (φ.open_target.mem_nhds (φ.map_source h1.1)), t2.eventually (hO.mem_nhds hy)] with z a1 a2 a3
    have b : π (φ.symm (φ' z)) = z := by rw [(h4 _ a2).2, φ'.left_inv a1]
    change φ.symm (φ' z) = _
    conv_rhs => rw [← b]
    exact (h.inv_proj hO hOU hi a3).symm
  refine ContMDiffAt.congr_of_eventuallyEq ?_ e.symm
  refine ContMDiffAt.comp (π y) ?_ (hφ'.smooth _ hφ'.1)
  rw [e1]; exact h1.smooth_symm _ (φ.map_source h1.1)

/-- The derivative of the inverse. -/
theorem d_inv {y : X.S} (hy : y ∈ O) (v : E2) : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (h.inv hO hOU hi) (π y) (tm X X' π y v) : E2) = v := by
  have h1 := ((h.inv_smooth hO hOU hi hy).mdifferentiableAt (by simp)).hasMFDerivAt.comp y (h.diff y (hOU hy)).hasMFDerivAt
  have h2 : (h.inv hO hOU hi) ∘ π =ᶠ[𝓝 y] id := by filter_upwards [hO.mem_nhds hy] with z hz using h.inv_proj hO hOU hi hz
  have h3 := (h1.congr_of_eventuallyEq h2.symm).mfderiv
  exact (congrArg (fun T : E2 →L[ℝ] E2 => T v) (h3.symm.trans mfderiv_id))

variable {W : EndSystem X} {W' : EndSystem X'} (pts : ∀ y ∈ O, π y ∈ W'.pts ↔ y ∈ W.pts) (hw : ∀ m, ∀ y ∈ O, y ∈ W.pts → W'.w m (π y) = W.w m y)

theorem inv_hol {y : X.S} (hy : y ∈ O) (v : E2) : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (h.inv hO hOU hi) (π y) (X'.j.J (π y) v) : E2) = X.j.J y (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (h.inv hO hOU hi) (π y) v) := by
  obtain ⟨u, rfl⟩ := (h.tm_bijective (hOU hy)).2 v
  rw [← h.holo y (hOU hy), h.d_inv hO hOU hi hy]
  exact congrArg (X.j.J y) (h.d_inv hO hOU hi hy u).symm

/-- **The inverse of `π` as a holomorphic map from an open subset of `X'` to `X`.** -/
def domLoc : Orientation.DomLoc W W' where
  τ := h.inv hO hOU hi
  smooth := by rintro _ ⟨y, hy, rfl⟩; exact (h.inv_smooth hO hOU hi hy).contMDiffWithinAt
  smooth_symm y hy := (h.contMDiffAt (hOU hy)).contMDiffWithinAt
  hol := by
    rintro _ ⟨y, hy, rfl⟩ v
    rw [h.inv_proj hO hOU hi hy]; exact h.inv_hol hO hOU hi hy v
  pts := by rintro _ ⟨y, hy, rfl⟩; rw [h.inv_proj hO hOU hi hy]; exact pts y hy
  w m := by rintro _ ⟨y, hy, rfl⟩ h1; rw [h.inv_proj hO hOU hi hy]; exact hw m y hy ((pts y hy).1 h1)

end Inv

end NodedSurface.IsHolCover

namespace Orientation

open EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame

/-! ## 2. The two parts of the surface -/

variable {X X' : NodedSurface} {W : EndSystem X} {W' : EndSystem X'} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {B' : W'.EndBundle F}
  {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {A' : X'.S → F →L[ℝ] E2 →L[ℝ] F}

variable {𝒩 : Type} {V : 𝒩 → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)]

/-- The point with the coordinate `q` of the neck `i`, at the puncture `b`. -/
def nkPt (Φ : Bool → ∀ i, B.Frame (V i) A) (R : 𝒩 → ℝ) (b : Bool) (i : 𝒩) (q : ℝ × ℝ) : X.S := X.polar (Φ b i).φ (pos b (R i) q)

/-- The part of `X` with `s < R_i - 1` at the punctures of the pairs. -/
def outer (Φ : Bool → ∀ i, B.Frame (V i) A) (R : 𝒩 → ℝ) : Set X.S := {y | ∀ b i, y ∉ ccap (Φ b i) (R i - 1)}

/-- The neck `|s| < 6`. -/
def ring (Φ : Bool → ∀ i, B.Frame (V i) A) (R : 𝒩 → ℝ) (i : 𝒩) : Set X.S := {y | ∃ q : ℝ × ℝ, |q.1| < 6 ∧ nkPt Φ R true i q = y}

/-- **A projection to a glued surface.** `π` identifies the point `(R + s, t)` at the first puncture of a pair with the point `(R - s, -t)` at the second one, and makes no other identification between the points which are used. The neighbourhoods `s > R_i - 6` of the punctures are disjoint and are in the domains of the frames. -/
structure NeckGlue (W' : EndSystem X') (π : X.S → X'.S) (U : Set X.S) (Φ : Bool → ∀ i, B.Frame (V i) A) (R : 𝒩 → ℝ) : Prop where
  cover : NodedSurface.IsHolCover (X := X) (X' := X') π U
  pts : ∀ y ∈ U, π y ∈ W'.pts ↔ y ∈ W.pts
  w : ∀ m, ∀ y ∈ U, y ∈ W.pts → W'.w m (π y) = W.w m y
  Γ : ∀ y ∈ U, π y ∈ W'.Γ ↔ y ∈ W.Γ
  D : ∀ y ∈ U, ∀ z ∈ U, s(π y, π z) ∈ W'.D ↔ s(y, z) ∈ W.D
  x_mem : ∀ b i, (Φ b i).x ∈ W.Γ
  mem : ∀ b i p, R i - 6 < p.1 → expPolar p ∈ (Φ b i).φ.target
  sub : ∀ b i, cap (Φ b i) (R i - 6) ⊆ (Φ b i).U
  sep : ∀ b i b' i', (b, i) ≠ (b', i') → Disjoint (cap (Φ b i) (R i - 6)) (cap (Φ b' i') (R i' - 6))
  outer_sub : outer Φ R ⊆ U
  ring_sub : ∀ i q, |q.1| < 6 → nkPt Φ R true i q ∈ U
  glue : ∀ i q, |q.1| < 6 → π (nkPt Φ R true i q) = π (nkPt Φ R false i q)
  inj : InjOn π (outer Φ R)
  inj_ring : ∀ i, InjOn π (ring Φ R i)
  outer_ring : ∀ i q, |q.1| < 6 → ∀ y ∈ outer Φ R, π y = π (nkPt Φ R true i q) → ∃ b, y = nkPt Φ R b i q
  ring_ring : ∀ i i' q q', i ≠ i' → |q.1| < 6 → |q'.1| < 6 → π (nkPt Φ R true i q) ≠ π (nkPt Φ R true i' q')
  surj : ∀ ζ, (∃ y ∈ outer Φ R, π y = ζ) ∨ ∃ i q, |q.1| < 6 ∧ π (nkPt Φ R true i q) = ζ

/-- **Bundles and zero order terms which agree under `π`** outside the middle of the necks, and frames on the necks. -/
structure NeckBdl (B' : W'.EndBundle F) (A' : X'.S → F →L[ℝ] E2 →L[ℝ] F) (π : X.S → X'.S) (Φ : Bool → ∀ i, B.Frame (V i) A) (J : ∀ i, ComplexStr (V i)) (R : 𝒩 → ℝ) where
  P : ∀ y ∈ outer Φ R, y ∉ W.pts → B'.P (π y) = B.P y
  K : ∀ y ∈ outer Φ R, y ∉ W.pts → B'.K (π y) = B.K y
  A : ∀ y ∈ outer Φ R, y ∉ W.pts → ∀ (v : F) (w : E2), A' (π y) v (tm X X' π y w) = A y v w
  J_eq : ∀ b i, (Φ b i).J₀ = J i
  Λ : ∀ i, X'.S → V i →L[ℝ] F
  Λ' : ∀ i, X'.S → F →L[ℝ] V i
  smooth : ∀ i q, |q.1| < 6 → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V i →L[ℝ] F) ∞ (Λ i) (π (nkPt Φ R true i q))
  smooth' : ∀ i q, |q.1| < 6 → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F →L[ℝ] V i) ∞ (Λ' i) (π (nkPt Φ R true i q))
  inv : ∀ i q, |q.1| < 6 → ∀ v, Λ' i (π (nkPt Φ R true i q)) (Λ i (π (nkPt Φ R true i q)) v) = v
  proj : ∀ i q, |q.1| < 6 → ∀ v, Λ i (π (nkPt Φ R true i q)) (Λ' i (π (nkPt Φ R true i q)) v) = B'.P (π (nkPt Φ R true i q)) v
  cplx : ∀ i q, |q.1| < 6 → ∀ v, B'.K (π (nkPt Φ R true i q)) (Λ i (π (nkPt Φ R true i q)) v) = Λ i (π (nkPt Φ R true i q)) ((J i).J v)
  side : ∀ b i q, R i - 6 < (pos b (R i) q).1 → (pos b (R i) q).1 < R i - 1 → Λ i (π (nkPt Φ R true i q)) = (Φ b i).Λ (nkPt Φ R b i q)

namespace NeckGlue

variable {π : X.S → X'.S} {U : Set X.S} {Φ : Bool → ∀ i, B.Frame (V i) A} {J : ∀ i, ComplexStr (V i)} {R : 𝒩 → ℝ} (G : NeckGlue W' π U Φ R)

/-! ## 3. The surface with necks -/

lemma lt_pos {i : 𝒩} {q : ℝ × ℝ} (hq : |q.1| < 6) (b : Bool) : R i - 6 < (pos b (R i) q).1 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hq
  cases b
  · change R i - 6 < R i - q.1; linarith
  · change R i - 6 < q.1 + R i; linarith

lemma abs_lt_of_pos {b : Bool} {i : 𝒩} {q : ℝ × ℝ} (h1 : R i - 6 < (pos b (R i) q).1) (h2 : (pos b (R i) q).1 < R i - 1) : |q.1| < 6 := by
  cases b
  · change R i - 6 < R i - q.1 at h1; change R i - q.1 < R i - 1 at h2; exact abs_lt.2 ⟨by linarith, by linarith⟩
  · change R i - 6 < q.1 + R i at h1; change q.1 + R i < R i - 1 at h2; exact abs_lt.2 ⟨by linarith, by linarith⟩

include G

lemma isOpen_outer [Finite 𝒩] : IsOpen (outer Φ R) := by
  have e : outer Φ R = (⋃ ci : Bool × 𝒩, ccap (Φ ci.1 ci.2) (R ci.2 - 1))ᶜ := by ext y; simp [outer]
  rw [e]
  exact (isClosed_iUnion_of_finite fun ci : Bool × 𝒩 => isClosed_ccap (r := R ci.2 - 6) (by linarith) (G.mem ci.1 ci.2)).isOpen_compl

lemma ring_eq (i : 𝒩) : ring Φ R i = cap (Φ true i) (R i - 6) \ ccap (Φ true i) (R i + 6) := by
  ext y
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hp := G.mem true i _ (lt_pos hq true)
    exact ⟨(polar_mem_cap hp).2 (lt_pos hq true), fun h => by
      have := (polar_mem_ccap hp).1 h
      change R i + 6 ≤ q.1 + R i at this
      linarith [(abs_lt.1 hq).2]⟩
  · rintro ⟨h1, h2⟩
    rcases cases_polar h1.1 with rfl | ⟨p, hp, rfl⟩
    · exact absurd ⟨(Φ true i).hφ.1, by rw [(Φ true i).hφ.2.1, norm_zero]; exact (Real.exp_pos _).le⟩ h2
    · obtain ⟨q, rfl⟩ := pos_surj true (R i) p
      have h3 := (polar_mem_cap hp).1 h1
      have h4 := not_le.1 fun h => h2 ((polar_mem_ccap hp).2 h)
      change R i - 6 < q.1 + R i at h3
      change q.1 + R i < R i + 6 at h4
      exact ⟨q, abs_lt.2 ⟨by linarith, by linarith⟩, rfl⟩

lemma isOpen_ring (i : 𝒩) : IsOpen (ring Φ R i) := by
  rw [G.ring_eq i]; exact (isOpen_cap _).sdiff (isClosed_ccap (r := R i - 6) (by linarith) (G.mem true i))

lemma ring_subset (i : 𝒩) : ring Φ R i ⊆ U := by rintro _ ⟨q, hq, rfl⟩; exact G.ring_sub i q hq

lemma nkPt_outer {b : Bool} {i : 𝒩} {q : ℝ × ℝ} (h1 : R i - 6 < (pos b (R i) q).1) (h2 : (pos b (R i) q).1 < R i - 1) : nkPt Φ R b i q ∈ outer Φ R := fun b' i' h => by
  have hp := G.mem b i _ h1
  by_cases e : (b, i) = (b', i')
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
    exact absurd ((polar_mem_ccap hp).1 h) (not_le.2 h2)
  · exact disjoint_left.1 (G.sep b i b' i' e) ((polar_mem_cap hp).2 h1) (ccap_sub_cap (by linarith) h)

lemma ring_notMem {i : 𝒩} {q : ℝ × ℝ} (hq : |q.1| < 6) (b : Bool) : nkPt Φ R b i q ∉ W.pts := (Φ b i).polar_notMem ⟨G.mem b i _ (lt_pos hq b), G.sub b i ((polar_mem_cap (G.mem b i _ (lt_pos hq b))).2 (lt_pos hq b))⟩

lemma proj_eq {b : Bool} {i : 𝒩} {q : ℝ × ℝ} (hq : |q.1| < 6) : π (nkPt Φ R true i q) = π (nkPt Φ R b i q) := by
  cases b
  exacts [G.glue i q hq, rfl]

variable [Nonempty X.S] [Finite 𝒩] (b : NeckBdl (B := B) B' A' π Φ J R)

omit G in
variable (B' A' J) in
/-- **The inverse of `π` outside the middle of the necks**, with the bundles. -/
def surfLoc (G : NeckGlue W' π U Φ R) (b : NeckBdl (B := B) B' A' π Φ J R) : SurfLoc B B' A A' :=
  let t : DomLoc W W' := G.cover.domLoc G.isOpen_outer G.outer_sub G.inj (fun y hy => G.pts y (G.outer_sub hy)) fun m y hy => G.w m y (G.outer_sub hy)
  { τ := t.τ
    smooth := t.smooth
    smooth_symm := t.smooth_symm
    hol := t.hol
    pts := t.pts
    w := t.w
    P := by
      rintro _ ⟨y, hy, rfl⟩ h
      rw [show t.τ (π y) = y from G.cover.inv_proj G.isOpen_outer G.outer_sub G.inj hy]
      exact b.P y hy fun h' => h ((G.pts y (G.outer_sub hy)).2 h')
    K := by
      rintro _ ⟨y, hy, rfl⟩ h
      rw [show t.τ (π y) = y from G.cover.inv_proj G.isOpen_outer G.outer_sub G.inj hy]
      exact b.K y hy fun h' => h ((G.pts y (G.outer_sub hy)).2 h')
    A := by
      rintro _ ⟨y, hy, rfl⟩ h v w
      obtain ⟨w, rfl⟩ := (G.cover.tm_bijective (G.outer_sub hy)).2 w
      rw [show t.τ (π y) = y from G.cover.inv_proj G.isOpen_outer G.outer_sub G.inj hy, b.A y hy fun h' => h ((G.pts y (G.outer_sub hy)).2 h')]
      exact congrArg _ (G.cover.d_inv G.isOpen_outer G.outer_sub G.inj hy w).symm }

omit G in
/-- **A glued surface is a surface with necks.** `C` are cut-off functions which are `1` for `s > R_i - 6`. -/
def neckSurf (G : NeckGlue W' π U Φ R) (b : NeckBdl (B := B) B' A' π Φ J R) (C : ∀ b i, (Φ b i).EndCut) (one : ∀ b i, ∀ y ∈ cap (Φ b i) (R i - 6), (C b i).χ.χ y = 1) : NeckSurf (surfLoc B' A' J G b) Φ J R where
  θ i := G.cover.domLoc (G.isOpen_ring i) (G.ring_subset i) (G.inj_ring i) (fun y hy => G.pts y (G.ring_subset i hy)) fun m y hy => G.w m y (G.ring_subset i hy)
  Λ := b.Λ
  Λ' := b.Λ'
  free i := by rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩ h; exact G.ring_notMem hq true ((G.pts _ (G.ring_sub i q hq)).1 h)
  smooth i := by rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact b.smooth i q hq
  smooth' i := by rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact b.smooth' i q hq
  inv i := by rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact b.inv i q hq
  proj i := by rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact b.proj i q hq
  cplx i := by rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact b.cplx i q hq
  J_eq := b.J_eq
  x_mem := G.x_mem
  mem := G.mem
  sub := G.sub
  sep := G.sep
  neck _ _ := Iff.rfl
  disj i i' h := disjoint_left.2 <| by
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩ ⟨_, ⟨q', hq', rfl⟩, e⟩
    exact G.ring_ring i i' q q' h hq hq' e.symm
  core c i q h1 h2 := by
    have hq := abs_lt_of_pos h1 h2
    have ho := G.nkPt_outer h1 h2
    change π (nkPt Φ R true i q) ∈ π '' outer Φ R ∧ G.cover.inv G.isOpen_outer G.outer_sub G.inj (π (nkPt Φ R true i q)) = nkPt Φ R c i q ∧ b.Λ i (π (nkPt Φ R true i q)) = _
    refine ⟨?_, ?_, b.side c i q h1 h2⟩
    · rw [G.proj_eq (b := c) hq]; exact ⟨_, ho, rfl⟩
    · rw [G.proj_eq (b := c) hq]; exact G.cover.inv_proj G.isOpen_outer G.outer_sub G.inj ho
  mid i q hq := by
    rintro ⟨y, hy, e⟩
    have hq6 : |q.1| < 6 := by linarith
    obtain ⟨c, rfl⟩ := G.outer_ring i q hq6 y hy e
    refine hy c i ((polar_mem_ccap (G.mem c i _ (lt_pos hq6 c))).2 ?_)
    obtain ⟨h1, h2⟩ := abs_le.1 hq
    cases c
    · change R i - 1 ≤ R i - q.1; linarith
    · change R i - 1 ≤ q.1 + R i; linarith
  cover ζ h := by
    rcases G.surj ζ with ⟨y, hy, rfl⟩ | ⟨i, q, hq, rfl⟩
    · exact absurd ⟨y, hy, rfl⟩ h
    · exact ⟨i, _, ⟨q, hq, rfl⟩, rfl⟩
  target y := by
    change ¬(∀ b i, y ∉ ccap (Φ b i) (R i - 1)) ↔ _
    simp only [not_forall, not_not]
  Γ_iff := by
    rintro _ ⟨y, hy, rfl⟩
    rw [show (surfLoc B' A' J G b).τ (π y) = y from G.cover.inv_proj G.isOpen_outer G.outer_sub G.inj hy]; exact G.Γ y (G.outer_sub hy)
  D_iff := by
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    rw [show (surfLoc B' A' J G b).τ (π y) = y from G.cover.inv_proj G.isOpen_outer G.outer_sub G.inj hy, show (surfLoc B' A' J G b).τ (π z) = z from G.cover.inv_proj G.isOpen_outer G.outer_sub G.inj hz]
    exact G.D y (G.outer_sub hy) z (G.outer_sub hz)
  C := C
  one := one

omit G in
/-- The cut-off functions exist, if the frames are defined for `s > R_i - 7` and `R_i ≥ 9`. -/
theorem exists_neckSurf (G : NeckGlue W' π U Φ R) (b : NeckBdl (B := B) B' A' π Φ J R) (hR : ∀ i, 9 ≤ R i) (m7 : ∀ b i p, R i - 7 < p.1 → expPolar p ∈ (Φ b i).φ.target) (s7 : ∀ b i, cap (Φ b i) (R i - 7) ⊆ (Φ b i).U) : Nonempty (NeckSurf (surfLoc B' A' J G b) Φ J R) := by
  have key : ∀ b i, ∃ C : (Φ b i).EndCut, ∀ y ∈ cap (Φ b i) (R i - 6), C.χ.χ y = 1 := fun b i => by
    obtain ⟨C, -, -, h⟩ := exists_endCut_cap (Φ := Φ b i) (Or.inl (G.x_mem b i)) (r := R i - 7) (r' := R i - 6) (by linarith [hR i]) (by linarith) (m7 b i) (s7 b i)
    exact ⟨C, fun y hy => (h y ⟨hy.1, hy.2.le⟩).1⟩
  choose C hC using key
  exact ⟨G.neckSurf b C hC⟩

end NeckGlue

end Orientation

end SFT
