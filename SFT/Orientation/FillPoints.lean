import SFT.Orientation.FillLines
import SFT.Orientation.FillNear

/-!
# The data of the filler at the zeros near a building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definition 3.1.7.

Let `f` be the filled section in the coordinates by sections near a building, `r = kfix` the retraction with fixed parameters. At the centre `Dr` is injective and the fibre is the whole space. At a zero `p ≠ 0` with positive gluing
parameters this is not so: the kernel of `Dr(p)` consists of the changes of the maps on the necks which the glued map does not see, and the filler maps them isomorphically to the forms which the glued forms do not see.

* **`IsFilledSection.exists_near`**: there is a neighbourhood of the building such that for all smooth zeros `p` of `f` on the model in it, `Df(p)` is injective on `ker Dr(p)` modulo the fibre at `p`, and its range is dense there.
* `exists_retraction_bundle`: the retraction and the bundle in its hypotheses exist.
* **`IsFilledSection.exists_fillData_near`**: if `Df(p)` is a Fredholm operator, it has the data `FillData` of a filler with the projections `Dr(p)` and the projection onto the fibre.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck
open SFT.Fredholm (Ambient OrbitChart k_ne_zero)

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Filler

open SFT BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord RetractBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {C : SecCoord X 𝒜 h}

/-! ## 1. Readings of forms -/

lemma pairSide_smul (j : Pr X.B) (b : Bool) (t : ℝ) (η : ((mapBundle 𝒜 h).sp 2 le_rfl) 0) (z : ℝ × ℝ) : pairSide C j b (t • η) z = t • pairSide C j b η z := by
  rw [pairSide, map_smul, _root_.smul_apply, map_smul, smul_comm]; rfl

/-- The readings are linear. -/
lemma ReadsPair.lin {j : Pr X.B} {S : ℝ} (hS : 0 < S) {η η' : ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {x x' : (pairY X j) 0} (h1 : ReadsPair C j S η x) (h2 : ReadsPair C j S η' x') (t : ℝ) : ReadsPair C j S (t • η + η') (t • x + x') :=
  fun hk g hg b s t' hs => by
    obtain ⟨f, hf⟩ := exists_isRep_one hk x
    obtain ⟨f', hf'⟩ := exists_isRep_one hk x'
    rw [pairSide_add, pairSide_smul, h1 hk f hf b s t' hs, h2 hk f' hf' b s t' hs, hg.eq_on (hf.lin hf' t) (!b) (show 0 < (s, t').1 from hS.trans_le hs)]

lemma ReadsPair.sub {j : Pr X.B} {S : ℝ} (hS : 0 < S) {η η' : ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {x x' : (pairY X j) 0} (h1 : ReadsPair C j S η x) (h2 : ReadsPair C j S η' x') : ReadsPair C j S (η - η') (x - x') := by
  have h3 := h2.lin hS h1 (-1)
  rwa [neg_one_smul, neg_one_smul, neg_add_eq_sub, neg_add_eq_sub] at h3

lemma ReadsPair.zero {j : Pr X.B} {S : ℝ} (hS : 0 < S) {η : ((mapBundle 𝒜 h).sp 2 le_rfl) 0} (h1 : ReadsPair C j S η (0 : (pairY X j) 0)) (b : Bool) {z : ℝ × ℝ} (hz : S ≤ z.1) : pairSide C j b η z = 0 := by
  have hk : 2 ≤ 2 + 0 := le_rfl
  obtain ⟨g, hg⟩ := exists_isRep_one hk (0 : (pairY X j) 0)
  have h2 := hg.lin hg (-1)
  rw [smul_zero, add_zero] at h2
  rw [h1 hk g hg b z.1 z.2 hz, hg.eq_on h2 (!b) (show 0 < (z.1, z.2).1 from hS.trans_le hz)]
  simp

variable (X) in
/-- The two sides of the neck `i` are the two half-cylinders of its pair. -/
theorem exists_sgn (C : SecCoord X 𝒜 h) (i : (NodedSurface.sigma X.Y).nodes) : ∃ σ : Bool, ∀ b, (X.𝓕.𝔅.necks X.hB).pt (i, xor σ b) = pairPt (pairOf X i, b) := by
  obtain ⟨i', σ, h1, -, -⟩ := exists_sides C (pairOf X i)
  obtain ⟨b, hb⟩ := pairOf_spec X i false
  have h4 : (X.𝓕.𝔅.necks X.hB).pt (i', xor σ b) = (X.𝓕.𝔅.necks X.hB).pt (i, false) := (h1 b).trans hb
  have h5 : i' = i := by
    by_contra hc
    have he : neckPt X i' (xor σ b) (0, 0) = neckPt X i false (0, 0) := congrArg (fun x => (NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart x) (0, 0)) h4
    refine Set.disjoint_left.1 ((X.𝓕.𝔅.necks X.hB).disj (i', xor σ b) (i, false) fun h => hc (congrArg Prod.fst h)) (polar_mem_disc _ (show (0 : ℝ) ≤ ((0, 0) : ℝ × ℝ).1 from le_rfl)) ?_
    change neckPt X i' (xor σ b) (0, 0) ∈ _
    rw [he]; exact polar_mem_disc _ (show (0 : ℝ) ≤ ((0, 0) : ℝ × ℝ).1 from le_rfl)
  subst h5
  exact ⟨σ, h1⟩

variable (C) in
/-- **The forms in the fibre at `p`**: `HatEq` holds at all necks with `a ≠ 0`. -/
def HatAll (p : (KSrc X 𝒜 h) 0) (η : ((mapBundle 𝒜 h).sp 2 le_rfl) 0) : Prop :=
  ∀ i, hatPar (C.fwd (inclK p)).1 i ≠ 0 → HatEq X.β (hatPar (C.fwd (inclK p)).1 i) (side C i true η) (side C i false η)

lemma side_smul (i : (NodedSurface.sigma X.Y).nodes) (b : Bool) (t : ℝ) (η : ((mapBundle 𝒜 h).sp 2 le_rfl) 0) (z : ℝ × ℝ) : side C i b (t • η) z = t • side C i b η z := by
  rw [side, map_smul, _root_.smul_apply, map_smul, smul_comm]; rfl

lemma HatAll.smul {p : (KSrc X 𝒜 h) 0} {η : ((mapBundle 𝒜 h).sp 2 le_rfl) 0} (hη : HatAll C p η) (t : ℝ) : HatAll C p (t • η) := fun i hi => by
  obtain ⟨h1, h2⟩ := hη i hi
  refine ⟨fun s t' hs => ?_, fun s t' hs hs' => ?_⟩
  · rw [side_smul, side_smul, (h1 s t' hs).1, (h1 s t' hs).2, smul_zero]; exact ⟨rfl, rfl⟩
  · simp only [side_smul]
    refine ⟨(congrArg (t • ·) (h2 s t' hs hs').1).trans ?_, (congrArg (t • ·) (h2 s t' hs hs').2).trans ?_⟩ <;> module

/-- **The fibre in terms of the readings**: if `η` is read at all pairs as `x_j` with `𝑓̂_a ⊕̂_a x_j = x_j`, then it is in the fibre. -/
theorem hatAll_of_reads {p : (KSrc X 𝒜 h) 0} {S : ℝ} (hd : GaugeDom C S p) {η : ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {x : ∀ j, (pairY X j) 0} (hr : ∀ j, ReadsPair C j S η (x j))
    (hx : ∀ j, SFT.gluCut 2 (wtP X j) (wtP_pos X j).le (wtP_mono X j) X.hβ (Option (Fin (finrank ℝ E))) (aK C j p) 0 (x j) = x j) : HatAll C p η := fun i hi => by
  rw [hatPar_eq_aK] at hi ⊢
  obtain ⟨σ, hσ⟩ := exists_sgn X C i
  set j := pairOf X i with hj
  set a := aK C j p with ha
  have ha' : ‖a‖ < 1 / 4 := norm_glE (hd.1.2 j)
  have hR := SFT.Orbit.three_lt_glLength hi ha'
  have hS := hd.2 j hi
  have hk : 2 ≤ 2 + 0 := le_rfl
  obtain ⟨g, hg⟩ := exists_isRep_one hk (x j)
  have hg' : IsRep hk (SFT.gluCut 2 (wtP X j) (wtP_pos X j).le (wtP_mono X j) X.hβ (Option (Fin (finrank ℝ E))) a 0 (x j)) g := by rw [hx j]; exact hg
  have hsd : ∀ b (z : ℝ × ℝ), side C i b η z = sideSgn σ • pairSide C j (xor σ b) η z := fun b z => by
    have h1 := side_eq_pairSide (C := C) (i := i) (σ := σ) (fun b => hσ b) rfl η (xor σ b) z
    rwa [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor] at h1
  -- the equations for the functions of the pair
  have key : ∀ b (s t : ℝ), |s - glLength a / 2| < 3 → pairSide C j b η (s, t) =
      X.β (s - glLength a / 2 - 2) • (X.β (s - glLength a / 2) • pairSide C j b η (s, t) + (1 - X.β (s - glLength a / 2)) • pairSide C j (!b) η (glLength a - s, glTwist a - t)) := fun b s t hs => by
    obtain ⟨h1, h2⟩ := abs_lt.1 hs
    have h3 := gluCut_values' X.hβ hi ha' hk hg hg' t (by linarith : 0 < s) (by linarith) (!b)
    rw [hr j hk g hg b s t (by linarith), hr j hk g hg (!b) _ _ (by linarith)]
    exact h3
  refine hatEq_of_mid X.hβ hR (fun s t hs => ?_) fun s t hs => ?_
  · have h1 : ∀ b, pairSide C j b η (s, t) = 0 := fun b => by rw [hr j hk g hg b s t (by linarith)]; exact gluCut_zero_values X.hβ hi ha' hk hg' (!b) hs
    rw [hsd, hsd, h1, h1, smul_zero]; exact ⟨rfl, rfl⟩
  · have e := X.hβ.symm (s - glLength a / 2)
    rw [neg_sub] at e
    have h1 := congrArg (sideSgn σ • ·) (key (xor σ true) s t hs)
    have h2 := congrArg (sideSgn σ • ·) (key (xor σ false) s t hs)
    have n1 : (!(xor σ true)) = xor σ false := by cases σ <;> rfl
    have n2 : (!(xor σ false)) = xor σ true := by cases σ <;> rfl
    rw [n1] at h1
    rw [n2] at h2
    simp only [hsd]
    refine ⟨h1.trans (by module), h2.trans ?_⟩
    rw [show X.β (glLength a / 2 - s) = 1 - X.β (s - glLength a / 2) by linarith]
    module

/-- **A form is zero** if it is zero off the middle parts of the necks and all its readings are zero. -/
theorem eq_zero_of_reads (Fc : FibreChange C) {p : (KSrc X 𝒜 h) 0} {S : ℝ} (hS : Fc.s₀ + 1 ≤ S) (hd : GaugeDom C S p) {η : ((mapBundle 𝒜 h).sp 2 le_rfl) 0}
    (h1 : ∀ y ∉ (endSystem δ X.hB).pts, (∀ i b, ∀ z : ℝ × ℝ, y = neckPt X i b z → hatPar (C.fwd (inclK p)).1 i ≠ 0 → z.1 ≤ glLength (hatPar (C.fwd (inclK p)).1 i) / 2 - 1) → evM 𝒜 h y η = 0)
    (h2 : ∀ j b (z : ℝ × ℝ), S ≤ z.1 → pairSide C j b η z = 0) : η = 0 := by
  classical
  refine (mapBundle 𝒜 h).ev_inj fun y => ?_
  by_cases hy : y ∈ (endSystem δ X.hB).pts
  · rw [((mapBundle 𝒜 h).ev_mem_forms _).1.zero y hy, ((mapBundle 𝒜 h).ev_mem_forms _).1.zero y hy]
  rw [map_zero]
  by_cases h3 : ∀ i b, ∀ z : ℝ × ℝ, y = neckPt X i b z → hatPar (C.fwd (inclK p)).1 i ≠ 0 → z.1 ≤ glLength (hatPar (C.fwd (inclK p)).1 i) / 2 - 1
  · exact h1 y hy h3
  · push Not at h3
    obtain ⟨i, b, z, rfl, hi, hz⟩ := h3
    rw [hatPar_eq_aK] at hi hz
    have h4 := hd.2 _ hi
    have hz' : S ≤ z.1 := by linarith
    have h0 := Fc.one_le
    obtain ⟨σ, hσ⟩ := exists_sgn X C i
    refine (Fc.side_eq_zero_iff η i b (by linarith) ?_).1 ?_
    · rw [Fc.χ_neck i b (hS.trans hz') (pairOf X i), if_pos rfl]; exact one_ne_zero
    · have h5 := side_eq_pairSide (C := C) (i := i) (σ := σ) (fun b => hσ b) rfl η (xor σ b) z
      rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor, h2 _ _ z hz', smul_zero] at h5
      exact h5

/-! ## 2. The filled section on the fibres of the retraction -/

variable {Fc : FibreChange C} {D : X.CRData} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc X 𝒜 h) 0)} {s₂ : ℝ}

/-- The charts of the filled section at all pairs. -/
theorem IsFilledSection.exists_charts (hf : IsFilledSection Fc D f W s₂) : ∃ (𝒵 : ∀ z, IfaceChart C z) (𝒩 : ∀ e, NodeChart C e), ∀ j, ∀ p ∈ W ∩ kquad X 𝒜 h, ReadsPair C j s₂ (f p) (crElH 𝒵 𝒩 j p + fillEl 𝒵 𝒩 j p) := by
  have h1 : ∀ z, ∃ Z : IfaceChart C z, ∀ p ∈ W ∩ kquad X 𝒜 h, ReadsPair C (.inl z) s₂ (f p) (fillLvlH (Z.nk 0) (Z.c.dataAt Z.γ.2 Z.hA Z.P.1.k (contDiff_phX 0)) (Z.c.dataAt Z.γ.2 Z.hA Z.P.1.k (contDiff_phY Z.P.1.k 0)) le_rfl
      (δ.wt (X.B.orbit z.1.1)) (δ.wt_pos _) (δ.wt_mono _) X.hβ 0 (vIf C z p) (unswapSc (finrank ℝ E) _ _ _ 0 (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from readK C (.inl z) p).2)) := fun z => by
    obtain ⟨P, γ, c, A, hA, i1, i2, i3, i4, i5, h6⟩ := hf.iface z
    exact ⟨⟨P, γ, c, A, hA, i1, i2, i3, i4, i5, fun ρ a x p₀ v hv hvD hv0 => crE_iface_iff z c hA i1 i3 i4 ρ a x p₀ v hv hvD hv0⟩, fun p hp => h6 0 p hp (vIf C z p) (by rw [cenPar, zero_add]; rfl)⟩
  have h2 : ∀ e, ∃ Z : NodeChart C e, ∀ p ∈ W ∩ kquad X 𝒜 h, ReadsPair C (.inr e) s₂ (f p) (fillLvlH (nodeVarNeck Z.hA 0) (nodeVarData Z.hA 0) (nodeVarData Z.hA 0) le_rfl (δ.wt none) (δ.wt_pos _) (δ.wt_mono _) X.hβ 0 (vNd C e p)
      (unswapSc (finrank ℝ E) _ _ _ 0 (show El C.Λ (toRN (finrank ℝ E)) (.inr e) from readK C (.inr e) p).2)) := fun e => by
    obtain ⟨A, hA, i1, i2, h3⟩ := hf.node e
    exact ⟨⟨A, hA, i1, i2⟩, h3⟩
  choose 𝒵 h𝒵 using h1
  choose 𝒩 h𝒩 using h2
  refine ⟨𝒵, 𝒩, fun j p hp => ?_⟩
  rcases j with z | e
  · exact h𝒵 z p hp
  · exact h𝒩 e p hp

/-- **The filled section on a fibre of `kfix`.** If `kfix q = p`, then `f(q) - f(p)` is read at all pairs as the filler at `q`. -/
theorem reads_filler {𝒵 : ∀ z, IfaceChart C z} {𝒩 : ∀ e, NodeChart C e} {S : ℝ} (hS : 0 < S) {W' : Set ((KSrc X 𝒜 h) 0)} (h1 : ∀ j, ∀ p ∈ W' ∩ kquad X 𝒜 h, ReadsPair C j S (f p) (crElH 𝒵 𝒩 j p + fillEl 𝒵 𝒩 j p))
    (h2 : ReadsCRH 𝒵 𝒩 Fc D W' S) {p q : (KSrc X 𝒜 h) 0} (hp : p ∈ W' ∩ kquad X 𝒜 h) (hpk : p ∈ C.kcore) (hpd : DomK C p) (hq : q ∈ W' ∩ kquad X 𝒜 h) (hk : kfix C q = p) (j : Pr X.B) :
    ReadsPair C j S (f q - f p) (fillEl 𝒵 𝒩 j q) := by
  have h3 := (h1 j q hq).sub hS (h2 j q hq)
  have h4 := (h1 j p hp).sub hS (h2 j p hp)
  rw [add_sub_cancel_left] at h3 h4
  rw [fillEl_core 𝒵 𝒩 hpd (hpk.2 j)] at h4
  have h5 := h3.sub hS h4
  have h6 : secK Fc D q = secK Fc D p := by rw [secK, secK, hk, kfix_eq_self C hpk]
  rw [h6, sub_sub_sub_cancel_right, sub_zero] at h5
  exact h5

/-! ## 3. The linearization at a zero near the centre -/

lemma aK_eq_of_kfix {p q : (KSrc X 𝒜 h) 0} (hk : kfix C q = p) (i : (NodedSurface.sigma X.Y).nodes) : hatPar (C.fwd (inclK q)).1 i = hatPar (C.fwd (inclK p)).1 i := by
  rw [hatPar_eq_aK, hatPar_eq_aK, ← hk, (neckG_kfix q _).1]

set_option maxHeartbeats 1600000 in
/-- **The kernel of `Dr(p)` and the filler at the zeros near a building.** There is a neighbourhood `W'` of the centre such that for every smooth zero `p ∈ W'` of the filled section on the model the following holds. Let `K` be the
linearization of `kfix` and `L` the one of `f` at `p`, given by the directional derivatives in the smooth directions with `v_r = 0`. Then

* `K v = 0` and `L v` in the fibre at `p` imply `v = 0`;
* for every smooth form `η` there is `v` with `K v = 0` such that `η - L v` is in the fibre at `p`. -/
theorem IsFilledSection.exists_near (hf : IsFilledSection Fc D f W s₂) (hL : LinkNear C) : ∃ W' ⊆ W, IsOpen W' ∧ kcen X 𝒜 h ∈ W' ∧ ∀ p ∈ W' ∩ C.kcore, p ∈ (KSrc X 𝒜 h).smooth → f p = 0 →
    ∀ (K : (KSrc X 𝒜 h) 0 →L[ℝ] (KSrc X 𝒜 h) 0) (L : (KSrc X 𝒜 h) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0), (∀ v, parOp X 𝒜 h 0 (K v) = parOp X 𝒜 h 0 v) → (∀ v, K v = 0 → v ∈ closure {w | w ∈ (KSrc X 𝒜 h).smooth ∧ K w = 0}) →
      (∀ v ∈ (KSrc X 𝒜 h).smooth, v.1.1 = 0 → Tendsto (fun t : ℝ => t⁻¹ • (kfix C (p + t • v) - p)) (𝓝[>] 0) (𝓝 (K v))) → (∀ v ∈ (KSrc X 𝒜 h).smooth, v.1.1 = 0 → Tendsto (fun t : ℝ => t⁻¹ • f (p + t • v)) (𝓝[>] 0) (𝓝 (L v))) →
        (∀ v, K v = 0 → HatAll C p (L v) → v = 0) ∧ ∀ η ∈ ((mapBundle 𝒜 h).sp 2 le_rfl).smooth, ∃ v, K v = 0 ∧ HatAll C p (η - L v) := by
  classical
  obtain ⟨𝒵, 𝒩, hrd⟩ := hf.exists_charts
  obtain ⟨W₁, a1, s₃, hcr⟩ := exists_readsCRH 𝒵 𝒩 hL Fc D
  obtain ⟨W₂, b1, b2, b3, hkc⟩ := hf.exists_mem_kcore
  have hs0 := Fc.one_le
  have hs1 := C.T.one_le
  set S := max (max s₂ s₃) (max (Fc.s₀ + 3) C.T.s₁) with hSd
  have S1 : s₂ ≤ S := (le_max_left _ _).trans (le_max_left _ _)
  have S2 : s₃ ≤ S := (le_max_right _ _).trans (le_max_left _ _)
  have S3 : Fc.s₀ + 3 ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have S4 : C.T.s₁ ≤ S := (le_max_right _ _).trans (le_max_right _ _)
  have S0 : 0 < S := by linarith
  obtain ⟨W₃, c1, c2, c3⟩ := exists_gaugeDom C S
  obtain ⟨W₄, d1, d2, d3⟩ := _root_.mem_nhds_iff.1 (eventually_all.2 fun e => eventually_nodeJ_sq (𝒜 := 𝒜) (h := h) (C := C) e (𝒩 e).near)
  obtain ⟨W₅, e1, e2, e3⟩ := _root_.mem_nhds_iff.1 a1
  obtain ⟨R, Wr, r1, r2, r3, -, r5, -, -, -, -⟩ := exists_retraction_fix (C := C) (Filter.univ_mem)
  refine ⟨W₂ ∩ W₃ ∩ W₄ ∩ W₅ ∩ Wr, fun p hp => b1 hp.1.1.1.1, (((b2.inter c1).inter d2).inter e2).inter r1, ⟨⟨⟨⟨b3, c2⟩, d3⟩, e3⟩, r3⟩, fun p hp hps hp0 K L hK hcl hKd hLd => ?_⟩
  set W' := W₂ ∩ W₃ ∩ W₄ ∩ W₅ ∩ Wr with hW'
  have oW' : IsOpen W' := (((b2.inter c1).inter d2).inter e2).inter r1
  have hpq : p ∈ kquad X 𝒜 h := hp.2.1
  have hpd : GaugeDom C S p := c3 p ⟨hp.1.1.1.1.2, hpq⟩
  -- the operators at the pairs
  have hO : ∀ j, Nonempty (PairOps 𝒵 𝒩 p j) := exists_pairOps 𝒵 𝒩 hpd.1 (fun j hj => by linarith [hpd.2 j hj]) fun e a x => d1 hp.1.1.1.2 e a x
  let O : ∀ j, PairOps 𝒵 𝒩 p j := fun j => (hO j).some
  have hR1 : ∀ j, ∀ q ∈ W' ∩ kquad X 𝒜 h, ReadsPair C j S (f q) (crElH 𝒵 𝒩 j q + fillEl 𝒵 𝒩 j q) := fun j q hq => (hrd j q ⟨b1 hq.1.1.1.1.1, hq.2⟩).mono S1
  have hR2 : ReadsCRH 𝒵 𝒩 Fc D W' S := fun j q hq => (hcr j q ⟨e1 hq.1.1.2, hq.2⟩).mono S2
  -- points `p + v` with equal parameters
  have hquad : ∀ {v : (KSrc X 𝒜 h) 0}, v.1.1 = 0 → p + v ∈ kquad X 𝒜 h := fun {v} hv m => by
    change 0 ≤ p.1.1 m + v.1.1 m
    rw [hv]; exact (add_zero (p.1.1 m)).symm ▸ hpq m
  have hKr : ∀ {v}, K v = 0 → v.1.1 = 0 ∧ v.1.2.1 = 0 ∧ v.2 = 0 := fun {v} hv => by
    have h1 := hK v
    rw [hv, map_zero, parOp_apply] at h1
    exact ⟨(congrArg (fun q : (KSrc X 𝒜 h) 0 => q.1.1) h1).symm, (congrArg (fun q : (KSrc X 𝒜 h) 0 => q.1.2.1) h1).symm, (congrArg (fun q : (KSrc X 𝒜 h) 0 => q.2) h1).symm⟩
  have hreads : ∀ {v}, SameP C (p + v) p → kfix C (p + v) = p → p + v ∈ W' → ∀ j, ReadsPair C j S (f (p + v)) ((O j).F (unE C j (readK C j (p + v)))) := fun {v} hs hk hv j => by
    have hv0 : v.1.1 = 0 := add_eq_left.1 (show p.1.1 + v.1.1 = p.1.1 from hs.r)
    have h1 := reads_filler S0 hR1 hR2 ⟨hp.1, hpq⟩ hp.2 hpd.1 ⟨hv, hquad hv0⟩ hk j
    rw [hp0, sub_zero, (O j).fill_eq _ hs.r hs.a (hs.sameE j)] at h1
    exact h1
  have hoff : ∀ {v}, v.1.1 = 0 → kfix C (p + v) = p → p + v ∈ W' → ∀ y ∉ (endSystem δ X.hB).pts, (∀ i b, ∀ z : ℝ × ℝ, y = neckPt X i b z → hatPar (C.fwd (inclK p)).1 i ≠ 0 → z.1 ≤ glLength (hatPar (C.fwd (inclK p)).1 i) / 2 - 1) →
      evM 𝒜 h y (f (p + v)) = 0 := fun {v} hv0 hk hv y hy hc => by
    have h1 := hf.eq_core (p + v) ⟨b1 hv.1.1.1.1, hquad hv0⟩ y hy fun i b z e hi => by rw [aK_eq_of_kfix hk] at hi ⊢; exact hc i b z e hi
    have h2 := hf.eq_core p ⟨b1 hp.1.1.1.1.1, hpq⟩ y hy hc
    rw [h1, hk]
    rw [kfix_eq_self C hp.2, hp0, map_zero] at h2
    exact h2.symm
  -- small multiples
  have hsmall : ∀ v : (KSrc X 𝒜 h) 0, ∀ᶠ t : ℝ in 𝓝[>] 0, p + t • v ∈ W' := fun v => by
    have h1 : Continuous fun t : ℝ => p + t • v := continuous_const.add (continuous_id.smul continuous_const)
    have h2 := h1.tendsto 0
    rw [zero_smul, add_zero] at h2
    exact (h2.mono_left nhdsWithin_le_nhds).eventually (oW'.mem_nhds hp.1)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  -- smooth directions in the kernel
  have hM0 : ∀ v ∈ (KSrc X 𝒜 h).smooth, K v = 0 → SameP C (p + v) p ∧ kfix C (p + v) = p ∧ (p + v ∈ W' → f (p + v) = L v) := fun v hvs hv => by
    obtain ⟨n1, n2, n3⟩ := hKr hv
    have h1 := hKd v hvs n1
    rw [hv] at h1
    have hs := sameP_of_deriv n1 n2 n3 h1
    have hk : kfix C (p + v) = p := by
      refine sub_eq_zero.1 (tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h1)
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [kfix_line O hp.2 hs t, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (ne_of_gt ht), one_smul]
    refine ⟨hs, hk, fun hvW => tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) (hLd v hvs n1)⟩
    filter_upwards [self_mem_nhdsWithin, hsmall v] with t ht htW
    have hkt : kfix C (p + t • v) = p := by rw [kfix_line O hp.2 hs t, hk, sub_self, smul_zero, add_zero]
    have n1' : (t • v).1.1 = 0 := (congrArg (t • ·) n1).trans (smul_zero t)
    have h3 : (-t) • f (p + v) + f (p + t • v) = 0 := by
      refine eq_zero_of_reads Fc (by linarith) hpd (fun y hy hc => ?_) fun j b z hz => ?_
      · rw [map_add, map_smul, hoff n1 hk hvW y hy hc, hoff n1' hkt htW y hy hc, smul_zero, add_zero]
      · have h4 := (hreads hs hk hvW j).lin S0 (hreads (hs.line t) hkt htW j) (-t)
        have h5 : (-t) • (O j).F (unE C j (readK C j (p + v))) + t • (O j).F (unE C j (readK C j (p + v))) = 0 := by rw [neg_smul, neg_add_cancel]
        rw [F_line O hp.2 hs, h5] at h4
        exact h4.zero S0 b hz
    rw [neg_smul, neg_add_eq_zero] at h3
    rw [← h3, smul_smul, inv_mul_cancel₀ (ne_of_gt ht), one_smul]
  -- all directions in the kernel
  have hM : ∀ v, K v = 0 → p + v ∈ W' → SameP C (p + v) p ∧ kfix C (p + v) = p ∧ f (p + v) = L v := fun v hv hvW => by
    obtain ⟨n1, n2, n3⟩ := hKr hv
    obtain ⟨w, hw, hwt⟩ := mem_closure_iff_seq_limit.1 (hcl v hv)
    have ht : Tendsto (fun n => p + w n) atTop (𝓝 (p + v)) := tendsto_const_nhds.add hwt
    have htW : ∀ᶠ n in atTop, p + w n ∈ W' := ht.eventually (oW'.mem_nhds hvW)
    have hc : Continuous (secO (X := X) (𝒜 := 𝒜) (h := h)) := (kerIncl X 𝒜 h 0).continuous.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))
    have hs : SameP C (p + v) p := by
      refine ⟨?_, ?_, ?_, ?_, fun e => ?_⟩
      · change p.1.1 + v.1.1 = _; rw [n1, add_zero]
      · change p.1.2.1 + v.1.2.1 = _; rw [n2, add_zero]
      · change p.2 + v.2 = _; rw [n3, add_zero]
      · exact tendsto_nhds_unique (((continuous_fst.comp hc).tendsto (p + v)).comp ht) (tendsto_const_nhds.congr fun n => ((hM0 _ (hw n).1 (hw n).2).1.par).symm)
      · exact tendsto_nhds_unique ((((continuous_ndVal e).comp hc).tendsto (p + v)).comp ht) (tendsto_const_nhds.congr fun n => ((hM0 _ (hw n).1 (hw n).2).1.node e).symm)
    have htQ : Tendsto (fun n => p + w n) atTop (𝓝[W' ∩ kquad X 𝒜 h] (p + v)) := tendsto_nhdsWithin_iff.2 ⟨ht, htW.mono fun n hn => ⟨hn, hquad (hKr (hw n).2).1⟩⟩
    have hvQ : p + v ∈ W' ∩ kquad X 𝒜 h := ⟨hvW, hquad n1⟩
    have k1 : ContinuousOn (kfix C) (W' ∩ kquad X 𝒜 h) := by
      have h1 : ContinuousOn R R.U := (R.isScSmooth 0).continuousOn_base
      exact (h1.congr fun q _ => (r5 q).symm).mono fun q hq => by rw [r2]; exact ⟨hq.1.2, hq.2⟩
    have k2 : ContinuousOn f (W' ∩ kquad X 𝒜 h) := (hf.smooth 0).continuousOn_base.mono fun q hq => ⟨b1 hq.1.1.1.1.1, hq.2⟩
    refine ⟨hs, ?_, ?_⟩
    · exact tendsto_nhds_unique ((k1 _ hvQ).tendsto.comp htQ) (tendsto_const_nhds.congr fun n => (hM0 _ (hw n).1 (hw n).2).2.1.symm)
    · exact tendsto_nhds_unique ((k2 _ hvQ).tendsto.comp htQ) (((L.continuous.tendsto v).comp hwt).congr' (htW.mono fun n hn => ((hM0 _ (hw n).1 (hw n).2).2.2 hn).symm))
  refine ⟨fun v hv hH => ?_, fun η hη => ?_⟩
  · -- injectivity
    obtain ⟨t, ht, htW⟩ := (hpos.and (hsmall v)).exists
    obtain ⟨q1, q2, q3⟩ := hM (t • v) (by rw [map_smul, hv, smul_zero]) htW
    have h1 : p + t • v ∈ C.kcore := by
      refine hkc _ ⟨htW.1.1.1.1, hquad ((congrArg (t • ·) (hKr hv).1).trans (smul_zero t))⟩ ?_
      rw [q3, map_smul]
      intro i hi
      rw [aK_eq_of_kfix q2] at hi ⊢
      exact hH.smul t i hi
    rw [kfix_eq_self C h1] at q2
    exact (smul_eq_zero.1 (add_eq_left.1 q2)).resolve_left (ne_of_gt ht)
  · -- the range is dense
    obtain ⟨G⟩ := nonempty_gaugeOps Fc
    let g : ∀ j, ScOperator (pairY X j) (pairY X j) := fun j => SFT.gluCut 2 (wtP X j) (wtP_pos X j).le (wtP_mono X j) X.hβ (Option (Fin (finrank ℝ E))) (aK C j p)
    have hgg : ∀ j x, g j 0 (g j 0 x) = g j 0 x := fun j x => SFT.gluCut_idem X.hβ ((norm_glE (hpd.1.2 j)).trans_le (SFT.quarter_le_stepRad (by norm_num))) 0 x
    have hy : ∀ j, G.R j 0 η - g j 0 (G.R j 0 η) ∈ (pairY X j).smooth := fun j => Submodule.sub_mem _ (op_mem_smooth _ hη) (op_mem_smooth _ (op_mem_smooth _ hη))
    choose k hk hkπ hkF using fun j => (O j).surj _ (hy j) (by change g j 0 _ = 0; rw [map_sub, hgg, sub_self])
    obtain ⟨v, hvs, hs, hkv, hF⟩ := exists_line O hp.2 hps k hk hkπ
    have hv0 : v.1.1 = 0 := add_eq_left.1 (show p.1.1 + v.1.1 = p.1.1 from hs.r)
    have hKv : K v = 0 := by
      refine tendsto_nhds_unique (hKd v hvs hv0) (tendsto_const_nhds.congr fun t => ?_)
      rw [kfix_line O hp.2 hs t, hkv, sub_self, smul_zero, add_zero, sub_self, smul_zero]
    refine ⟨v, hKv, ?_⟩
    obtain ⟨t, ht, htW⟩ := (hpos.and (hsmall v)).exists
    have ht0 : t ≠ 0 := ne_of_gt ht
    obtain ⟨q1, q2, q3⟩ := hM (t • v) (by rw [map_smul, hKv, smul_zero]) htW
    -- the reading of `η`
    have hη' : ∀ j, ReadsPair C j S η (G.R j 0 η) := fun j hk' g' hg' b s t' hs' => by
      have h1 := G.R_rep j hk' η g' hg' b (s, t') (show 0 < s by linarith)
      rw [h1, cutAt_one (by change Fc.s₀ + 2 + 1 ≤ s; linarith), one_smul]
    refine hatAll_of_reads hpd (x := fun j => g j 0 (G.R j 0 η)) (fun j => ?_) fun j => hgg j _
    have h1 := (hreads q1 q2 htW j).lin S0 (hη' j) (-t⁻¹)
    rw [q3, map_smul, F_line O hp.2 hs, hF, hkF, smul_smul, smul_smul, neg_mul, inv_mul_cancel₀ ht0, neg_one_smul, neg_one_smul, neg_add_eq_sub, neg_add_eq_sub, sub_sub_cancel] at h1
    exact h1

/-! ## 4. The data of the filler in the centred coordinates -/

/-- The directional derivatives of an sc-differentiable map. -/
lemma tendsto_dir {E' : ScBanach} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {G : E' 0 → V} {U : Set (E' 0)} {z y : E' 1} {A : E' 0 →L[ℝ] V} (h1 : HasFDerivWithinAt (fun x : E' 1 => G (E'.toBase 1 x)) (A.comp (E'.toBase 1)) (E'.lvlSet U 1) z)
    (hy : ∀ᶠ t : ℝ in 𝓝[>] 0, E'.toBase 1 z + t • E'.toBase 1 y ∈ U) : Tendsto (fun t : ℝ => t⁻¹ • (G (E'.toBase 1 z + t • E'.toBase 1 y) - G (E'.toBase 1 z))) (𝓝[>] 0) (𝓝 (A (E'.toBase 1 y))) := by
  let B : Set ℝ := {t | E'.toBase 1 z + t • E'.toBase 1 y ∈ U}
  have h2 : HasDerivWithinAt (fun t : ℝ => z + t • y) y B 0 := by simpa using (((hasDerivAt_id (0 : ℝ)).smul_const y).const_add z).hasDerivWithinAt
  have h3 : MapsTo (fun t : ℝ => z + t • y) B (E'.lvlSet U 1) := fun t ht => by
    rw [ScBanach.mem_lvlSet, map_add, map_smul]; exact ht
  have h4 := HasFDerivWithinAt.comp_hasDerivWithinAt_of_eq (0 : ℝ) h1 h2 h3 (by rw [zero_smul, add_zero])
  have h5 := hasDerivWithinAt_iff_tendsto_slope.1 h4
  have h6 : 𝓝[>] (0 : ℝ) ≤ 𝓝[B \ {0}] 0 := by
    refine le_inf inf_le_left (le_principal_iff.2 ?_)
    filter_upwards [hy, self_mem_nhdsWithin] with t ht ht'
    exact ⟨ht, ne_of_gt ht'⟩
  refine (h5.mono_left h6).congr fun t => ?_
  simp only [slope_def_module, Function.comp_apply, sub_zero, map_add, map_smul, zero_smul, add_zero]

set_option maxHeartbeats 1600000 in
/-- **The data of the filler at the zeros near a building** (HWZ, Definition 3.1.7 (3), at every zero of the chart). There is a neighbourhood `W'` of the centre `c` with the following property. Let `r` be the retraction with fixed
parameters, defined in `W'`, and `𝓜` a strong bundle over the model whose fibre at `p` consists of the forms with `HatEq` on all necks with `a ≠ 0`, with the Cauchy–Riemann section as a section. Let `z` be a smooth point of the retract with
`f(c + z) = 0` at which the linearization `L` of `v ↦ f(c + v)` is a Fredholm operator. Then `L` has the data `FillData` with the projections `Dr(z)` and `Γ(z)`: `L` maps the tangent space of the retract to the fibre, and the
part of `L` between the complements is an isomorphism. -/
theorem IsFilledSection.exists_fillData_near (hf : IsFilledSection Fc D f W s₂) (hL : LinkNear C) : ∃ W' ⊆ W, IsOpen W' ∧ kcen X 𝒜 h ∈ W' ∧ ∀ (r : ScRetraction (KSrc X 𝒜 h) (kquad X 𝒜 h)), (∀ p, r p = kfix C p) → r.U ⊆ W' →
    r.retract = r.U ∩ C.kcore → ∀ {O : Set ((KSrc X 𝒜 h) 0)} (hrO : r.retract ⊆ O) (𝓜 : RetractBundle (KSrc X 𝒜 h) ((mapBundle 𝒜 h).sp 2 le_rfl) (kquad X 𝒜 h) O),
    (∀ (p : O) (η : ((mapBundle 𝒜 h).sp 2 le_rfl) 0), η ∈ 𝓜.fib p ↔
      ∀ i, hatPar (C.fwd (inclK p.1)).1 i ≠ 0 → HatEq X.β (hatPar (C.fwd (inclK p.1)).1 i) (side C i true η) (side C i false η)) →
    (∀ u ∈ O, 𝓜.R (u, Fc.A (C.fwd (inclK u)) (D.s (C.fwd (inclK u)))) = (u, Fc.A (C.fwd (inclK u)) (D.s (C.fwd (inclK u))))) →
    ∀ (z : (KSrc X 𝒜 h) 1) (hzU : (KSrc X 𝒜 h).toBase 1 z ∈ (𝓜.tr r kcen_mem_smooth kcen_add_mem hrO).U), (KSrc X 𝒜 h).toBase 1 z ∈ (KSrc X 𝒜 h).smooth → (KSrc X 𝒜 h).toBase 1 z ∈ (trRetr r kcen_mem_smooth kcen_add_mem).retract →
      f (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 z) = 0 → (scDeriv (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (trRetr r kcen_mem_smooth kcen_add_mem).U (fun v => f (kcen X 𝒜 h + v)) z).IsFredholm →
        ∃ d : SFT.Orientation.FillData (scDeriv (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (trRetr r kcen_mem_smooth kcen_add_mem).U (fun v => f (kcen X 𝒜 h + v)) z),
          d.p = scDeriv (trRetr r kcen_mem_smooth kcen_add_mem).U (trRetr r kcen_mem_smooth kcen_add_mem) z ∧ d.q = StrongRetr.ρCLM (𝓜.tr r kcen_mem_smooth kcen_add_mem hrO).isRetraction hzU := by
  obtain ⟨W', w1, w2, w3, key⟩ := hf.exists_near hL
  refine ⟨W', w1, w2, w3, fun r hr hrW hrt O hrO 𝓜 hfib hs z hzU hzs hzr hz0 hF => ?_⟩
  set c := kcen X 𝒜 h with hc
  have hcs : c ∈ (KSrc X 𝒜 h).smooth := kcen_mem_smooth
  set r' := trRetr r kcen_mem_smooth kcen_add_mem with hr'
  set p := c + (KSrc X 𝒜 h).toBase 1 z with hp
  have hpr : p ∈ r.retract := (mem_trRetr_retract r kcen_mem_smooth kcen_add_mem).1 hzr
  have hpU : p ∈ r.U := r.retract_subset hpr
  have hpk : p ∈ C.kcore := by rw [hrt] at hpr; exact hpr.2
  have hzl : z ∈ (KSrc X 𝒜 h).lvlSet r'.U 1 := hzU
  have hrel := r'.relOpen
  have hg : IsScSmooth (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) r'.U fun v => f (c + v) := by
    have h1 : IsScSmooth (E := KSrc X 𝒜 h) (F := KSrc X 𝒜 h) r'.U fun v => c + v := (isScSmooth_const_of_mem_smooth hrel.isScDomain hcs).add hrel.isScDomain (isScSmooth_id hrel.isScDomain)
    have h2 : r.U ⊆ W ∩ kquad X 𝒜 h := fun q hq => by
      obtain ⟨G, -, e⟩ := r.relOpen.relOpen
      exact ⟨w1 (hrW hq), (e.subset hq).2⟩
    exact IsScSmooth.comp hrel.isScDomain r.isScDomain (hf.smooth.of_subset r.isScDomain h2) h1 fun v hv => hv
  set K := scDeriv r'.U r' z with hKd
  set L := scDeriv (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) r'.U (fun v => f (c + v)) z with hLd
  have dK := (r'.isScSmooth.isSc1.isSc1With_scDeriv).hasFDerivWithinAt z hzl
  have dL := (hg.isSc1.isSc1With_scDeriv).hasFDerivWithinAt z hzl
  -- the parameters
  have hT : ∀ v, parOp X 𝒜 h 0 (K v) = parOp X 𝒜 h 0 v := by
    have hT' : ∀ u, parOp X 𝒜 h 0 (r' u) = parOp X 𝒜 h 0 u := fun u => by
      change parOp X 𝒜 h 0 (r (c + u) - c) = _
      have h1 : parOp X 𝒜 h 0 (r (c + u)) = parOp X 𝒜 h 0 (c + u) := by rw [hr, parOp_apply, parOp_apply]; rfl
      rw [map_sub, h1, map_add, add_sub_cancel_left]
    have h1 : HasFDerivWithinAt (fun x : (KSrc X 𝒜 h) 1 => parOp X 𝒜 h 0 ((KSrc X 𝒜 h).toBase 1 x)) ((parOp X 𝒜 h 0).comp (K.comp ((KSrc X 𝒜 h).toBase 1))) ((KSrc X 𝒜 h).lvlSet r'.U 1) z :=
      ((parOp X 𝒜 h 0).hasFDerivAt.comp_hasFDerivWithinAt z dK).congr (fun x _ => (hT' _).symm) (hT' _).symm
    have h2 : HasFDerivWithinAt (fun x : (KSrc X 𝒜 h) 1 => parOp X 𝒜 h 0 ((KSrc X 𝒜 h).toBase 1 x)) ((parOp X 𝒜 h 0).comp ((KSrc X 𝒜 h).toBase 1)) ((KSrc X 𝒜 h).lvlSet r'.U 1) z := ((parOp X 𝒜 h 0).comp ((KSrc X 𝒜 h).toBase 1)).hasFDerivWithinAt
    have h3 := (r'.isScDomain.uniqueDiffWithinAt 1 z hzl).eq h1 h2
    exact fun v => congrFun (((KSrc X 𝒜 h).denseRange_inclK 0 1).equalizer ((parOp X 𝒜 h 0).continuous.comp K.continuous) (parOp X 𝒜 h 0).continuous (funext fun x => DFunLike.congr_fun h3 x)) v
  -- the kernel is the closure of its smooth points
  have hKK : ∀ v, K (K v) = K v := Polyfold.scDeriv_r_idem_at (𝓜.tr r kcen_mem_smooth kcen_add_mem hrO).relOpen (𝓜.tr r kcen_mem_smooth kcen_add_mem hrO).isRetraction hzr
  have hcl : ∀ v, K v = 0 → v ∈ closure {w | w ∈ (KSrc X 𝒜 h).smooth ∧ K w = 0} := fun v hv => by
    have h1 : Continuous fun w => w - K w := continuous_id.sub K.continuous
    have h3 : MapsTo (fun w => w - K w) ((KSrc X 𝒜 h).smooth : Set ((KSrc X 𝒜 h) 0)) {w | w ∈ (KSrc X 𝒜 h).smooth ∧ K w = 0} := fun w hw =>
      ⟨Submodule.sub_mem _ hw (r'.isScSmooth.isSc1.scDeriv_mem_smooth hzU hzs hw), by rw [map_sub, hKK, sub_self]⟩
    have h2 := map_mem_closure h1 ((KSrc X 𝒜 h).dense_smooth 0 v) h3
    simp only [hv, sub_zero] at h2
    exact h2
  -- lines in the domain
  have hline : ∀ v : (KSrc X 𝒜 h) 0, v.1.1 = 0 → ∀ᶠ t : ℝ in 𝓝[>] 0, (KSrc X 𝒜 h).toBase 1 z + t • v ∈ r'.U := fun v hv => by
    obtain ⟨G, hG, e⟩ := hrel.relOpen
    have h1 : Continuous fun t : ℝ => (KSrc X 𝒜 h).toBase 1 z + t • v := continuous_const.add (continuous_id.smul continuous_const)
    have h2 := h1.tendsto 0
    rw [zero_smul, add_zero] at h2
    have hz' : (KSrc X 𝒜 h).toBase 1 z ∈ G ∩ kquad X 𝒜 h := e ▸ hzU
    filter_upwards [(h2.mono_left nhdsWithin_le_nhds).eventually (hG.mem_nhds hz'.1)] with t ht
    rw [e]
    refine ⟨ht, fun m => ?_⟩
    change 0 ≤ ((KSrc X 𝒜 h).toBase 1 z).1.1 m + t * v.1.1 m
    rw [hv]
    change 0 ≤ ((KSrc X 𝒜 h).toBase 1 z).1.1 m + t * 0
    rw [mul_zero, add_zero]; exact hz'.2 m
  have hr0 : r p = p := r.apply_eq_self_of_mem_retract hpr
  have hKt : ∀ v ∈ (KSrc X 𝒜 h).smooth, v.1.1 = 0 → Tendsto (fun t : ℝ => t⁻¹ • (kfix C (p + t • v) - p)) (𝓝[>] 0) (𝓝 (K v)) := fun v hvs hv => by
    obtain ⟨y, rfl⟩ := (KSrc X 𝒜 h).mem_smooth_iff.1 hvs 1
    refine (tendsto_dir (G := r') dK (hline _ hv)).congr fun t => ?_
    change t⁻¹ • (r (c + (_ + _)) - c - (r p - c)) = _
    rw [sub_sub_sub_cancel_right, hr0, ← add_assoc, hr]
  have hLt : ∀ v ∈ (KSrc X 𝒜 h).smooth, v.1.1 = 0 → Tendsto (fun t : ℝ => t⁻¹ • f (p + t • v)) (𝓝[>] 0) (𝓝 (L v)) := fun v hvs hv => by
    obtain ⟨y, rfl⟩ := (KSrc X 𝒜 h).mem_smooth_iff.1 hvs 1
    refine (tendsto_dir (G := fun v => f (c + v)) dL (hline _ hv)).congr fun t => ?_
    change t⁻¹ • (f (c + (_ + _)) - f p) = _
    rw [hz0, sub_zero, ← add_assoc]
  have hps : p ∈ (KSrc X 𝒜 h).smooth := Submodule.add_mem _ hcs hzs
  obtain ⟨k1, k2⟩ := key p ⟨hrW hpU, hpk⟩ hps hz0 K L hT hcl hKt hLt
  -- the fibre
  have hfb : ∀ η, StrongRetr.ρ (𝓜.tr r kcen_mem_smooth kcen_add_mem hrO).R ((KSrc X 𝒜 h).toBase 1 z) η = η ↔ HatAll C p η := fun η =>
    ((𝓜.tr r kcen_mem_smooth kcen_add_mem hrO).mem_fib (u := ⟨_, hzr⟩)).symm.trans ((𝓜.mem_fib_tr r kcen_mem_smooth kcen_add_mem hrO).trans (hfib _ _))
  refine SFT.Orientation.exists_fillData_at (𝓜.tr r kcen_mem_smooth kcen_add_mem hrO).relOpen (𝓜.tr r kcen_mem_smooth kcen_add_mem hrO).isRetraction (fb := fun v => f (c + v)) hg hzr hzU (fun _ _ => rfl) (fun x hx => ?_) hz0 hF
    (fun v hv hv' => k1 v hv ((hfb _).1 hv')) (((mapBundle 𝒜 h).sp 2 le_rfl).dense_smooth 0) fun η hη => ?_
  · have hx' : x ∈ r'.retract := hx
    have h1 := (mem_trRetr_retract r kcen_mem_smooth kcen_add_mem).1 hx'
    have h2 : f (c + x) = Fc.A (C.fwd (inclK (c + x))) (D.s (C.fwd (inclK (c + x)))) := by rw [hrt] at h1; exact hf.eq_sec _ ⟨w1 (hrW h1.1), h1.2⟩
    rw [(𝓜.tr r kcen_mem_smooth kcen_add_mem hrO).image_eq]
    refine (𝓜.tr r kcen_mem_smooth kcen_add_mem hrO).mem_K_iff.2 ⟨hx', ?_⟩
    simp only [h2]
    exact 𝓜.tr_sec r kcen_mem_smooth kcen_add_mem hrO hs x hx'
  · obtain ⟨v, h1, h2⟩ := k2 η hη
    exact ⟨v, h1, (hfb _).2 h2⟩

/-- **The retraction and the bundle exist**: in every neighbourhood of the centre there are `r` and `𝓜` with the conditions of `exists_fillData_near`, and the centre is in the image of `r`. -/
theorem exists_retraction_bundle (Fc : FibreChange C) (D : X.CRData) {𝒰 : Set ((KSrc X 𝒜 h) 0)} (h𝒰 : 𝒰 ∈ 𝓝 (kcen X 𝒜 h)) :
    ∃ (r : ScRetraction (KSrc X 𝒜 h) (kquad X 𝒜 h)) (O : Set ((KSrc X 𝒜 h) 0)) (𝓜 : RetractBundle (KSrc X 𝒜 h) ((mapBundle 𝒜 h).sp 2 le_rfl) (kquad X 𝒜 h) O), (∀ p, r p = kfix C p) ∧ r.U ⊆ 𝒰 ∧ r.retract = r.U ∩ C.kcore ∧ r.retract ⊆ O ∧
      kcen X 𝒜 h ∈ r.retract ∧ (∀ (p : O) (η : ((mapBundle 𝒜 h).sp 2 le_rfl) 0), η ∈ 𝓜.fib p ↔
        ∀ i, hatPar (C.fwd (inclK p.1)).1 i ≠ 0 → HatEq X.β (hatPar (C.fwd (inclK p.1)).1 i) (side C i true η) (side C i false η)) ∧
      ∀ u ∈ O, 𝓜.R (u, Fc.A (C.fwd (inclK u)) (D.s (C.fwd (inclK u)))) = (u, Fc.A (C.fwd (inclK u)) (D.s (C.fwd (inclK u)))) := by
  obtain ⟨R, 𝒱, 𝓑, 𝓜, hO, -, -, r3, r4, -, -, -, -, -, -, -, -, -, m1, -, m3⟩ := C.exists_bundle_hat Fc D (Filter.univ_mem)
  obtain ⟨-, G, hG, e⟩ := R.relOpen
  have hc : kcen X 𝒜 h ∈ G := by rw [r3, e] at r4; exact r4.1.1
  obtain ⟨r, Wr, q1, q2, q3, q4, q5, -, q7, q8, -⟩ := exists_retraction_fix (C := C) (inter_mem h𝒰 (hG.mem_nhds hc))
  refine ⟨r, R.retract, 𝓜, q5, fun p hp => ?_, q8, fun p hp => ?_, q7, m1, m3.choose⟩
  · rw [q2] at hp; exact (q4 hp.1).1
  · rw [q8, q2] at hp
    rw [r3, e]; exact ⟨⟨(q4 hp.1.1).2, hp.1.2⟩, hp.2⟩

end SFT.Filler
