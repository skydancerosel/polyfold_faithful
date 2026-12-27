import SFT.Perturbation.PieceFormsPush
import SFT.Perturbation.DecompositionNear

/-!
# The cut-off functions for the forms on a piece

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.2, 11.3 and 13; blueprint for the consistent perturbations, D1.7 (κ4).

Let `b` be a piece, and `h_x(z, ·)` the coordinates at the ends for the parameter `z = (τ, p)`. The points of depth `≤ M` in the discs at the free punctures of the piece are the points with `|h_x| ≥ r`, `r = e^{-2πM}`, for all ends `x` which are not inner ends.

* `PieceInput.zone b A z r`: the points `w` of the image of the piece with `|h_x(z, w)| ≥ r` for all ends `x ∈ A` whose disc contains `w`.
* `PieceInput.eventually_zone`: for `z` near `(τ₀, centre)` these sets lie in each other, for different `r`.
* **`PieceInput.eventually_rep_mem`**: if `Θ_r(w) = [y']`, where `w` lies in the set for `r` and `y'` lies in the half of the necks (`s < R/2 + 1`), then `y'` lies in the set for `r' < r`, for all `z` near `(τ₀, centre)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Perturbation

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily EndSystem ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}
  {X : ChartData δ} {K : Type} {𝔛 : PieceInput X K} {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {OΛ : ∀ c, Set (Λ × (X.𝓕.T.F c).𝔡.E)}
  {D : ∀ c, NodalDiscs (X.Y c) (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)} {τ₀ : Λ} {Γf Γf' : ∀ c, (X.Y c).S → DiscFamily (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)} {S : ∀ c, VaryGluing (X.𝓕.T.F c) (D c) τ₀}
  [CompactSpace Q] [HasProperEmbedding E Q] [Nonempty Q] [Finite K]

namespace PieceInput

/-! ## 1. The zones -/

variable (𝔛 Γf S) in
/-- **The zone**: the points `w` of the image of the piece `b` with `|h_x(z, w)| ≥ r` for all ends `x ∈ A` whose disc contains `w`. -/
def zone (b : K) (A : Set (RawEnd X.B)) (z : Λ × X.Sp 0) (r : ℝ) : Set X.Srf.S :=
  {w | w ∈ range (𝔛.e b) ∧ ∀ x ∈ A, w ∈ (rawDiscs S Γf z).D x → r ≤ ‖(rawDiscs S Γf z).h x w‖}

variable (𝔛 Γf S) in
/-- The points with `|h_x| > r`. -/
def zone' (b : K) (A : Set (RawEnd X.B)) (z : Λ × X.Sp 0) (r : ℝ) : Set X.Srf.S :=
  {w | w ∈ range (𝔛.e b) ∧ ∀ x ∈ A, w ∈ (rawDiscs S Γf z).D x → r < ‖(rawDiscs S Γf z).h x w‖}

variable (𝔛) in
/-- The ends which are not inner ends of the pieces. -/
abbrev outer : Set (RawEnd X.B) := (innerEnds 𝔛.hC 𝔛.hR 𝔛.hI)ᶜ

variable {b : K} {A : Set (RawEnd X.B)} {z : Λ × X.Sp 0} {r r' : ℝ}

theorem zone'_subset_zone : 𝔛.zone' Γf S b A z r ⊆ 𝔛.zone Γf S b A z r := fun _ h => ⟨h.1, fun x hx hw => (h.2 x hx hw).le⟩

theorem zone_subset_zone' (h : r' < r) : 𝔛.zone Γf S b A z r ⊆ 𝔛.zone' Γf S b A z r' := fun _ hw => ⟨hw.1, fun x hx h1 => h.trans_le (hw.2 x hx h1)⟩

theorem finite_rawEnd : Finite (RawEnd X.B) := by
  have hfF : Finite (FreePunct X.B) := (X.hB.finite_neg.union X.hB.finite_pos).to_subtype
  exact inferInstance

/-- The discs are open, and the coordinates continuous. -/
theorem isTop_rawDiscs (h𝔇 : PieceDiscs 𝔛 D Γf Γf') (hO : ∀ c, rawPar S z c ∈ OΛ c) : (rawDiscs S Γf z).IsTop univ :=
  isTop_discsAt (𝔅 := X.𝓕.𝔅) (RawEnd.pt_mem (B := X.B)) (RawEnd.pt_injective X.hB) (isDiscMap_raw (𝓕 := X.𝓕) (D := D) Γf Γf' hO h𝔇.inv)

theorem isClosed_range_e (b : K) : IsClosed (range (𝔛.e b)) := by
  have hcomp : CompactSpace (𝔛.fam b).Srf.S := inferInstance
  exact (isCompact_range (𝔛.hR b).emb.continuous).isClosed

theorem isOpen_range_e (b : K) : IsOpen (range (𝔛.e b)) := (𝔛.hR b).emb.emb.isOpen_range

theorem isClosed_zone (h𝔇 : PieceDiscs 𝔛 D Γf Γf') (hO : ∀ c, rawPar S z c ∈ OΛ c) : IsClosed (𝔛.zone Γf S b A z r) := by
  have hT := isTop_rawDiscs (S := S) h𝔇 hO
  have e : 𝔛.zone Γf S b A z r = range (𝔛.e b) ∩ ⋂ x ∈ A, ((rawDiscs S Γf z).D x ∩ {w | ‖(rawDiscs S Γf z).h x w‖ < r})ᶜ := by
    ext w
    simp only [zone, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff, not_and, not_lt]
  rw [e]
  refine (isClosed_range_e b).inter (isClosed_biInter fun x _ => IsOpen.isClosed_compl ?_)
  exact (hT.cont x (mem_univ _)).norm.isOpen_inter_preimage (hT.isOpen x (mem_univ _)) isOpen_Iio

theorem isOpen_zone' (h𝔇 : PieceDiscs 𝔛 D Γf Γf') (hO : ∀ c, rawPar S z c ∈ OΛ c) (hr : r < 1) : IsOpen (𝔛.zone' Γf S b A z r) := by
  have hT := isTop_rawDiscs (S := S) h𝔇 hO
  have hf := finite_rawEnd (X := X)
  have e : 𝔛.zone' Γf S b A z r = range (𝔛.e b) ∩ ⋂ x ∈ A, {w | w ∈ (rawDiscs S Γf z).D x ∧ ‖(rawDiscs S Γf z).h x w‖ ≤ r}ᶜ := by
    ext w
    simp only [zone', mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff, not_and, not_le]
  rw [e]
  exact (isOpen_range_e b).inter (A.toFinite.isOpen_biInter fun x _ => (hT.isClosed x (mem_univ _) r hr).isOpen_compl)

/-- The coordinate at a point of a disc. -/
theorem rawDiscs_symm (x : RawEnd X.B) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) : (rawDiscs S Γf z).h x ((X.𝓕.𝔅.chart x.pt).symm ζ) = rawMap Γf D (rawPar S z) x ζ :=
  discsAt_h (g := rawMap Γf D (rawPar S z)) RawEnd.pt_mem hζ

/-- **The coordinates at the ends are uniformly close** to those for `(τ₀, centre)`. -/
theorem eventually_rawMap_near (h𝔇 : PieceDiscs 𝔛 D Γf Γf') {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 (τ₀, X.center), ∀ (x : RawEnd X.B) (ζ : ℂ), ‖ζ‖ ≤ 1 → ‖rawMap Γf D (rawPar S z) x ζ - rawMap Γf D (rawPar S (τ₀, X.center)) x ζ‖ < ε := by
  have hf := finite_rawEnd (X := X)
  have h0 : ∀ c, rawPar S (τ₀, X.center) c ∈ OΛ c := (eventually_rawPar_mem S).self_of_nhds
  refine eventually_all.2 fun x => ?_
  have h1 := (isCompact_closedBall (0 : ℂ) 1).eventually_forall_of_forall_eventually (x₀ := (τ₀, X.center)) (P := fun (z : Λ × X.Sp 0) (ζ : ℂ) => ‖rawMap Γf D (rawPar S z) x ζ - rawMap Γf D (rawPar S (τ₀, X.center)) x ζ‖ < ε) fun ζ _ => by
    have c1 := continuousAt_rawMap (Γf := Γf) (S := S) x h0 ζ
    have c2 : ContinuousAt (fun w : (Λ × X.Sp 0) × ℂ => rawMap Γf D (rawPar S (τ₀, X.center)) x w.2) ((τ₀, X.center), ζ) :=
      ((isDiscMap_raw (𝓕 := X.𝓕) (D := D) Γf Γf' h0 h𝔇.inv x).cont.comp continuous_snd).continuousAt
    have c3 := (c1.sub c2).norm
    have h2 : ‖rawMap Γf D (rawPar S (τ₀, X.center)) x ζ - rawMap Γf D (rawPar S (τ₀, X.center)) x ζ‖ < ε := by rw [sub_self, norm_zero]; exact hε
    exact c3.eventually (gt_mem_nhds h2)
  exact h1.mono fun z hz ζ hζ => hz ζ (mem_closedBall_zero_iff.2 hζ)

/-- **The zones for `z` and for `(τ₀, centre)`** lie in each other. -/
theorem eventually_zone (h𝔇 : PieceDiscs 𝔛 D Γf Γf') (h : r' < r) : ∀ᶠ z in 𝓝 (τ₀, X.center), ∀ (b : K) (A : Set (RawEnd X.B)),
    𝔛.zone Γf S b A z r ⊆ 𝔛.zone Γf S b A (τ₀, X.center) r' ∧ 𝔛.zone Γf S b A (τ₀, X.center) r ⊆ 𝔛.zone Γf S b A z r' := by
  filter_upwards [eventually_rawMap_near (S := S) h𝔇 (sub_pos.2 h)] with z hz b A
  have key : ∀ x : RawEnd X.B, ∀ w ∈ (rawDiscs S Γf z).D x, ‖(rawDiscs S Γf z).h x w - (rawDiscs S Γf (τ₀, X.center)).h x w‖ < r - r' := fun x w hw => by
    obtain ⟨ζ, hζ, rfl⟩ := (mem_discsAt_iff RawEnd.pt_mem).1 hw
    rw [rawDiscs_symm x hζ.le, rawDiscs_symm x hζ.le]; exact hz x ζ hζ.le
  refine ⟨fun w hw => ⟨hw.1, fun x hx hwx => ?_⟩, fun w hw => ⟨hw.1, fun x hx hwx => ?_⟩⟩
  · have h1 := hw.2 x hx hwx
    have h2 := key x w hwx
    have h3 := norm_sub_norm_le ((rawDiscs S Γf z).h x w) ((rawDiscs S Γf (τ₀, X.center)).h x w)
    linarith
  · have h1 := hw.2 x hx hwx
    have h2 := key x w hwx
    have h3 := norm_sub_norm_le ((rawDiscs S Γf (τ₀, X.center)).h x w) ((rawDiscs S Γf z).h x w)
    rw [norm_sub_rev] at h3
    linarith

/-! ## 2. The representatives -/

/-- **The inner ends of one piece**: if the disc of an inner end meets the image of the piece `b`, then the discs of this end and of its partner lie in all zones of `b`. -/
theorem disc_subset_zone' (h𝔇 : PieceDiscs 𝔛 D Γf Γf') (hO : ∀ c, rawPar S z c ∈ OΛ c) {c : X.I} {x : nodalPts (X.Y c)} (hx : (.inl ⟨c, x⟩ : RawEnd X.B) ∉ 𝔛.outer) {w : X.Srf.S} (hw : w ∈ (rawDiscs S Γf z).D (.inl ⟨c, x⟩)) (hwb : w ∈ range (𝔛.e b)) :
    (rawDiscs S Γf z).D (.inl ⟨c, x⟩) ⊆ 𝔛.zone' Γf S b 𝔛.outer z r ∧ (rawDiscs S Γf z).D (.inl ⟨c, partner x⟩) ⊆ 𝔛.zone' Γf S b 𝔛.outer z r := by
  have hdisc := isDiscs_discsAt (𝔅 := X.𝓕.𝔅) (RawEnd.pt_mem (B := X.B)) (RawEnd.pt_injective X.hB) (isDiscMap_raw (𝓕 := X.𝓕) (D := D) Γf Γf' hO h𝔇.inv)
  have h1 : (.inl ⟨c, x⟩ : RawEnd X.B) ∈ innerEnds 𝔛.hC 𝔛.hR 𝔛.hI := not_not.1 hx
  obtain ⟨b', x', h2⟩ := h1
  obtain ⟨c₁, x₁, -, h4, h5, -⟩ := RawEnd.map_inl (𝔛.hC b') (𝔛.hR b') (𝔛.hI b') X.hB x'.2
  have h4' : RawEnd.map (𝔛.hC b') (𝔛.hR b') (𝔛.hI b') (.inl x') = .inl ⟨c₁, x₁⟩ := h4
  obtain ⟨rfl, h7⟩ := Sigma.mk.inj (Sum.inl_injective (h4'.symm.trans h2))
  obtain rfl := eq_of_heq h7
  -- the discs lie in the image of the piece `b'`
  have hr : ∀ y' : RawEnd (𝔛.C b'), (rawDiscs S Γf z).D (RawEnd.map (𝔛.hC b') (𝔛.hR b') (𝔛.hI b') y') ⊆ range (𝔛.e b') := fun y' v hv => by
    obtain ⟨ζ, hζ, rfl⟩ := (mem_discsAt_iff RawEnd.pt_mem).1 hv
    rw [RawEnd.pt_map]
    exact ⟨_, 𝔛.hD b' _ (RawEnd.pt_mem y') ζ (mem_closedBall_zero_iff.2 hζ.le)⟩
  obtain rfl : b' = b := by
    obtain ⟨v, hv⟩ := hr _ (h2.symm ▸ hw)
    obtain ⟨v', hv'⟩ := hwb
    exact congrArg Sigma.fst (𝔛.inj (show (fun x : Σ b, (NodedSurface.sigma (𝔛.Y' b)).S => 𝔛.e x.1 x.2) ⟨b', v⟩ = (fun x : Σ b, (NodedSurface.sigma (𝔛.Y' b)).S => 𝔛.e x.1 x.2) ⟨b, v'⟩ from hv.trans hv'.symm))
  have hin : ∀ y' : RawEnd (𝔛.C b'), RawEnd.map (𝔛.hC b') (𝔛.hR b') (𝔛.hI b') y' ∈ innerEnds 𝔛.hC 𝔛.hR 𝔛.hI → (rawDiscs S Γf z).D (RawEnd.map (𝔛.hC b') (𝔛.hR b') (𝔛.hI b') y') ⊆ 𝔛.zone' Γf S b' 𝔛.outer z r := fun y' hy' v hv =>
    ⟨hr y' hv, fun x'' hx'' hv'' => absurd (hdisc.disj _ (mem_univ _) _ (mem_univ _) _ hv'' hv ▸ hy') hx''⟩
  constructor
  · rw [← h2]; exact hin _ ⟨b', x', rfl⟩
  · have h6 : (.inl ⟨c₁, partner x₁⟩ : RawEnd X.B) = RawEnd.map (𝔛.hC b') (𝔛.hR b') (𝔛.hI b') (.inl ⟨x'.1, partner x'.2⟩) := h5.symm
    rw [h6]; exact hin _ ⟨b', _, rfl⟩

/-- **The necks are long** for `z` near `(τ₀, centre)`. -/
theorem eventually_long (M : ℝ) : ∀ᶠ z : Λ × X.Sp 0 in 𝓝 (τ₀, X.center), ∀ i, hatPar z.2.1 i ≠ 0 → M < glLength (hatPar z.2.1 i) := by
  refine eventually_all.2 fun i => ?_
  have h1 : ContinuousAt (hatPar : (GSp δ X.hB X.N) 0 → X.Srf.nodes → ℂ) X.center.1 := (continuousOn_of_isScSmooth (isScSmooth_hatPar (hB := X.hB) (N := X.N))).continuousAt ((isOpen_glueOpen X.hB).mem_nhds (GlueReg.of_mem X.toFam.center_dom).mem)
  have h2 : Tendsto (fun z : Λ × X.Sp 0 => hatPar z.2.1 i) (𝓝 (τ₀, X.center)) (𝓝 (hatPar X.center.1 i)) := ((continuous_apply i).tendsto _).comp (h1.tendsto.comp ((continuous_fst.comp continuous_snd).tendsto (τ₀, X.center)))
  have h3 : hatPar X.center.1 i = 0 := glPar_zero X.v₀ i.1
  rw [h3] at h2
  exact h2.eventually (eventually_lt_glLength M)

/-- **The constants in the necks inside the pieces**: the condition on the constants `c(b_x)` gives the condition on the constants of the gluing. -/
theorem exists_neckRadius (h𝔇 : PieceDiscs 𝔛 D Γf Γf') : ∃ R₁ > 0, ∀ᶠ z in 𝓝 (τ₀, X.center), ∀ (c : X.I) (x : nodalPts (X.Y c)), (.inl ⟨c, x⟩ : RawEnd X.B) ∉ 𝔛.outer → ∀ ζ : ℂ,
    (rawConst S z c (nodeOf x) ≠ 0 → ‖rawConst S z c (nodeOf x)‖ < R₁ * ‖ζ‖) → ((splitPar X.𝓕 c z).2.1 (nodeOf x) ≠ 0 → ‖gluingConst ((splitPar X.𝓕 c z).2.1 (nodeOf x))‖ / (S c).ρ < ‖ζ‖) := by
  have one : ∀ x : Σ c, nodalPts (X.Y c), ∃ R > 0, ∀ᶠ z in 𝓝 (τ₀, X.center), (.inl x : RawEnd X.B) ∉ 𝔛.outer → ∀ ζ : ℂ,
      (rawConst S z x.1 (nodeOf x.2) ≠ 0 → ‖rawConst S z x.1 (nodeOf x.2)‖ < R * ‖ζ‖) → ((splitPar X.𝓕 x.1 z).2.1 (nodeOf x.2) ≠ 0 → ‖gluingConst ((splitPar X.𝓕 x.1 z).2.1 (nodeOf x.2))‖ / (S x.1).ρ < ‖ζ‖) := by
    rintro ⟨c, x⟩
    by_cases hx : (.inl ⟨c, x⟩ : RawEnd X.B) ∈ 𝔛.outer
    · exact ⟨1, one_pos, Eventually.of_forall fun _ h => absurd hx h⟩
    have hx1 : (.inl ⟨c, x⟩ : RawEnd X.B) ∈ innerEnds 𝔛.hC 𝔛.hR 𝔛.hI := not_not.1 hx
    have i2 := h𝔇.inner c x hx1
    have i3 : ∀ w ∈ OΛ c, ∀ z, ((D c).Γ (partner x)).G (w, z) = z := by
      obtain ⟨b', x', h2⟩ := hx1
      obtain ⟨c₁, x₁, -, h4, h5, -⟩ := RawEnd.map_inl (𝔛.hC b') (𝔛.hR b') (𝔛.hI b') X.hB x'.2
      have h4' : RawEnd.map (𝔛.hC b') (𝔛.hR b') (𝔛.hI b') (.inl x') = .inl ⟨c₁, x₁⟩ := h4
      obtain ⟨rfl, h7⟩ := Sigma.mk.inj (Sum.inl_injective (h4'.symm.trans h2))
      obtain rfl := eq_of_heq h7
      exact h𝔇.inner _ _ ⟨b', _, h5⟩
    obtain ⟨β, b1, b2⟩ := (S c).exists_neckConst x i2 i3
    set M : ℝ := ‖Complex.exp (β (τ₀, 0))‖ + 1 with hM
    have hM0 : 0 < M := by positivity
    have b3 : ∀ᶠ y in 𝓝 (τ₀, (0 : (X.𝓕.T.F c).Param)), ‖Complex.exp (β y)‖ < M := (Complex.continuous_exp.continuousAt.comp b1.self_of_nhds.continuousAt).norm.eventually (gt_mem_nhds (lt_add_one _))
    have hρ := (S c).ρ_pos
    refine ⟨(S c).ρ / M, by positivity, ?_⟩
    filter_upwards [(tendsto_splitPar (𝓕 := X.𝓕) (τ₀ := τ₀) X.v₀ c).eventually (b2.and b3)] with z ⟨a1, a2⟩ _ ζ h1 h2
    have a1' : gluingConst ((splitPar X.𝓕 c z).2.1 (nodeOf x)) = rawConst S z c (nodeOf x) * Complex.exp (β (splitPar X.𝓕 c z)) := a1
    have h3 : rawConst S z c (nodeOf x) ≠ 0 := fun h => h2 (gluingConst_eq_zero_iff.1 (by rw [a1', h, zero_mul]))
    have h4 := h1 h3
    rw [a1', norm_mul, div_lt_iff₀ hρ]
    have h5 : ‖rawConst S z c (nodeOf x)‖ * ‖Complex.exp (β (splitPar X.𝓕 c z))‖ ≤ ‖rawConst S z c (nodeOf x)‖ * M := mul_le_mul_of_nonneg_left a2.le (norm_nonneg _)
    refine h5.trans_lt ((mul_lt_mul_of_pos_right h4 hM0).trans_eq ?_)
    field_simp
  choose R hR h using one
  obtain ⟨R₁, h1, h2⟩ : ∃ r > 0, ∀ x, r ≤ R x := by
    have : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x, r ≤ R x := eventually_all.2 fun x => nhdsWithin_le_nhds ((eventually_lt_nhds (hR x)).mono fun _ a => a.le)
    obtain ⟨r, a, b⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨r, b, a⟩
  refine ⟨R₁, h1, ?_⟩
  filter_upwards [eventually_all.2 h] with z hz c x hx ζ h3
  exact hz ⟨c, x⟩ hx ζ fun h4 => (h3 h4).trans_le (mul_le_mul_of_nonneg_right (h2 _) (norm_nonneg _))

/-- **A representative in a neck inside the piece.** -/
theorem exists_neckRep (h𝔇 : PieceDiscs 𝔛 D Γf Γf') (h0 : ∀ c, rawPar S (τ₀, X.center) c ∈ OΛ c) (hz : X.toFam.Nice z.2) {c : X.I} {x : nodalPts (X.Y c)} (hxo : (.inl ⟨c, x⟩ : RawEnd X.B) ∉ 𝔛.outer) {ζ : ℂ} (hζ : ‖ζ‖ < 1)
    (hw : (X.𝓕.𝔅.chart (RawEnd.pt (.inl ⟨c, x⟩ : RawEnd X.B))).symm ζ ∈ range (𝔛.e b)) (ho : ((S c).o (splitPar X.𝓕 c z)).1 = (splitPar X.𝓕 c z).2)
    (hn : ∃ ζ' : ℂ, ‖ζ'‖ < 1 ∧ (X.𝓕.T.F c).𝒟.pt x ζ' ∈ (X.𝓕.T.F c).𝒟.dom ((X.𝓕.T.F c).c .exponential ((S c).o (splitPar X.𝓕 c z))) ∧
      (S c).map (splitPar X.𝓕 c z) ((X.𝓕.T.F c).𝒟.pt x ζ) = (X.𝓕.T.F c).𝒟.proj ((X.𝓕.T.F c).c .exponential ((S c).o (splitPar X.𝓕 c z))) ((X.𝓕.T.F c).𝒟.pt x ζ')) :
    ∃ y₂ ∈ 𝔛.zone' Γf S b 𝔛.outer (τ₀, X.center) r', y₂ ∈ (X.toFam.side z.2 hz).dom ∧ RawTo S z ((X.𝓕.𝔅.chart (RawEnd.pt (.inl ⟨c, x⟩ : RawEnd X.B))).symm ζ) y₂ := by
  obtain ⟨ζ', n2, n3, n4⟩ := hn
  have hsym : ∀ v : ℂ, (X.𝓕.𝔅.chart (RawEnd.pt (.inl ⟨c, x⟩ : RawEnd X.B))).symm v = (⟨c, (X.𝓕.S.G c).𝒟.pt x v⟩ : X.Srf.S) := fun v => by
    have h5 := symm_rawEnd X.hB X.𝓕.𝔅 x v
    rw [X.𝓕.discs c] at h5; exact h5
  have ho' : X.𝓕.parO z.2 c = (S c).o (splitPar X.𝓕 c z) := Subtype.ext ((optO_val _ (hz.par c)).trans ho.symm)
  have hx : (X.𝓕.𝔅.chart (RawEnd.pt (.inl ⟨c, x⟩ : RawEnd X.B))).symm ζ ∈ (rawDiscs S Γf (τ₀, X.center)).D (.inl ⟨c, x⟩) := (mem_discsAt_iff RawEnd.pt_mem).2 ⟨ζ, hζ, rfl⟩
  refine ⟨⟨c, (X.𝓕.S.G c).𝒟.pt x ζ'⟩, ?_, ?_, ?_⟩
  · exact (disc_subset_zone' (S := S) h𝔇 h0 hxo hx hw).1 ((mem_discsAt_iff RawEnd.pt_mem).2 ⟨ζ', n2, hsym ζ'⟩)
  · refine (CenterFam.mem_dom_piece hz).2 ?_
    change _ ∈ (X.𝓕.S.G c).𝒟.dom (X.𝓕.T.plumb (X.𝓕.parO z.2) c)
    rw [show X.𝓕.T.plumb (X.𝓕.parO z.2) c = (X.𝓕.T.F c).c .exponential ((S c).o (splitPar X.𝓕 c z)) from congrArg ((X.𝓕.T.F c).c .exponential) ho']
    exact n3
  · rw [hsym ζ]
    exact ⟨c, _, _, rfl, rfl, n4.symm⟩

/-- **The representatives of `Θ_r(w)`**: if `w` lies in the zone for `r`, in the part which is used for the radius `R`, then `Θ_r(w)` has a representative in the zone for `r' < r`, for all `z` near `(τ₀, centre)`. -/
theorem exists_zoneRep (h𝔇 : PieceDiscs 𝔛 D Γf Γf') (b : K) : ∃ R₁ > 0, ∀ R ≤ R₁, ∀ r r' : ℝ, 0 < r' → r' < r → r ≤ 1 → ∀ᶠ z in 𝓝 (τ₀, X.center), ∀ hz : X.toFam.Nice z.2,
    ∀ w ∈ 𝔛.zone Γf S b 𝔛.outer (τ₀, X.center) r, w ∈ (rawPairs X.B (rawConst S z)).dom (rawDiscs S Γf z) R univ →
      ∃ y₂ ∈ 𝔛.zone' Γf S b 𝔛.outer (τ₀, X.center) r', y₂ ∈ (X.toFam.side z.2 hz).dom ∧ RawTo S z w y₂ := by
  obtain ⟨R₁, hR₁, hneck⟩ := exists_neckRadius (S := S) h𝔇
  refine ⟨R₁, hR₁, fun R hRR r r' hr' hrr hr1 => ?_⟩
  have h0 : ∀ c, rawPar S (τ₀, X.center) c ∈ OΛ c := (eventually_rawPar_mem S).self_of_nhds
  have hgm := isDiscMap_raw (𝓕 := X.𝓕) (D := D) Γf Γf' h0 h𝔇.inv
  have hcent := isCentre_discsAt (𝔅 := X.𝓕.𝔅) (RawEnd.pt_mem (B := X.B)) hgm
  obtain ⟨ρ₀, hρ₀, hρ₀'⟩ : ∃ r > 0, ∀ c, r ≤ (S c).ρ := by
    have : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ c, r ≤ (S c).ρ := eventually_all.2 fun c => nhdsWithin_le_nhds ((eventually_lt_nhds (S c).ρ_pos).mono fun _ a => a.le)
    obtain ⟨r, a, b⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨r, b, a⟩
  have hcomp : CompactSpace X.Srf.S := inferInstance
  have c1 : IsCompact (𝔛.zone Γf S b univ (τ₀, X.center) (min r ρ₀) ∩ 𝔛.zone Γf S b 𝔛.outer (τ₀, X.center) r) := ((isClosed_zone (S := S) h𝔇 h0).inter (isClosed_zone (S := S) h𝔇 h0)).isCompact
  have c2 : ∀ q ∈ 𝔛.zone Γf S b univ (τ₀, X.center) (min r ρ₀) ∩ 𝔛.zone Γf S b 𝔛.outer (τ₀, X.center) r, q ∉ X.B.punct ∪ X.Srf.nodalPts := fun q hq hqp => by
    obtain ⟨x, rfl⟩ := RawEnd.exists_pt hqp
    have h1 := hq.1.2 x (mem_univ _) (hcent.1 x (mem_univ _))
    have h2 : (rawDiscs S Γf (τ₀, X.center)).h x x.pt = 0 := hcent.2 x (mem_univ _)
    rw [h2, norm_zero] at h1
    exact absurd h1 (not_le.2 (lt_min (hr'.trans hrr) hρ₀))
  have ev := eventually_rawTo_dom (S := S) c1 c2 (isOpen_zone' (S := S) h𝔇 h0 (hrr.trans_le hr1)) fun q hq => zone_subset_zone' hrr hq.2
  filter_upwards [ev, hneck, eventually_rawPar_mem S, eventually_all.2 fun c => (tendsto_splitPar (𝓕 := X.𝓕) (τ₀ := τ₀) X.v₀ c).eventually ((S c).neck.and (S c).o_val)] with z a1 a2 hO a4 hz w hw hwd
  have hdom : (X.toFam.side z.2 hz).dom = MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar z.2.1) := CenterFam.dom_eq hz
  by_cases hw0 : w ∈ 𝔛.zone Γf S b univ (τ₀, X.center) (min r ρ₀)
  · obtain ⟨y₂, e1, e2, e3⟩ := a1 w ⟨hw0, hw⟩
    exact ⟨y₂, e1, by rw [hdom]; exact e2, e3⟩
  obtain ⟨x, hx, hx2⟩ : ∃ x : RawEnd X.B, w ∈ (rawDiscs S Γf (τ₀, X.center)).D x ∧ ‖(rawDiscs S Γf (τ₀, X.center)).h x w‖ < min r ρ₀ := by
    by_contra hcon
    push Not at hcon
    exact hw0 ⟨hw.1, fun x _ hx => hcon x hx⟩
  have hxo : x ∉ 𝔛.outer := fun hxo => absurd (hw.2 x hxo hx) (not_le.2 (hx2.trans_le (min_le_left _ _)))
  obtain ⟨⟨c, x⟩, rfl⟩ : ∃ x' : Σ c, nodalPts (X.Y c), x = .inl x' := by
    obtain ⟨b', x', h2⟩ := not_not.1 hxo
    obtain ⟨c₁, x₁, -, h4, -⟩ := RawEnd.map_inl (𝔛.hC b') (𝔛.hR b') (𝔛.hI b') X.hB x'.2
    exact ⟨⟨c₁, x₁⟩, h2.symm.trans h4⟩
  obtain ⟨ζ, hζ, rfl⟩ := (mem_discsAt_iff RawEnd.pt_mem).1 hx
  have hid : ∀ {z : Λ × X.Sp 0}, (∀ c, rawPar S z c ∈ OΛ c) → (rawDiscs S Γf z).h (.inl ⟨c, x⟩) ((X.𝓕.𝔅.chart (RawEnd.pt (.inl ⟨c, x⟩ : RawEnd X.B))).symm ζ) = ζ := fun {z} hz => (rawDiscs_symm _ hζ.le).trans (h𝔇.inner c x (not_not.1 hxo) _ (hz c) ζ)
  rw [hid h0] at hx2
  have hnk := a2 c x hxo ζ fun h3 => by
    have h4 := hwd.2 (.inl ⟨c, x⟩) ⟨_, rfl⟩ h3 hx
    exact (h4.trans_eq (congrArg (fun v : ℂ => R * ‖v‖) (hid hO))).trans_le (mul_le_mul_of_nonneg_right hRR (norm_nonneg _))
  obtain ⟨-, n2, n3, n4⟩ := (a4 c).1 x ζ (hx2.trans_le ((min_le_right _ _).trans (hρ₀' c))) hnk
  exact exists_neckRep h𝔇 h0 hz hxo hζ hw.1 (a4 c).2 ⟨_, n2, n3, n4⟩

/-- **Two points in the two halves of a neck**: if one lies in the zone and near the node, the other one lies in the zone. -/
theorem zone_neck (h𝔇 : PieceDiscs 𝔛 D Γf Γf') (h0 : ∀ c, rawPar S (τ₀, X.center) c ∈ OΛ c) {s' : ℝ} (hs'' : ∀ x : RawEnd X.B, ∀ ζ : ℂ, ‖ζ‖ < s' → ‖rawMap Γf D (rawPar S (τ₀, X.center)) x ζ‖ < r') {i : X.toFam.Srf.nodes} {β : Bool} {u v : ℂ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) (hsmall : ‖u‖ < s')
    (e1 : (X.toFam.Nk.φ (i, β)).symm u ∈ 𝔛.zone' Γf S b 𝔛.outer (τ₀, X.center) r') : (X.toFam.Nk.φ (i, !β)).symm v ∈ 𝔛.zone' Γf S b 𝔛.outer (τ₀, X.center) r' := by
  obtain ⟨c, x, q1, q2⟩ : ∃ c, ∃ x : nodalPts (X.Y c), X.toFam.Nk.pt (i, β) = ⟨c, x.1⟩ ∧ X.toFam.Nk.pt (i, !β) = ⟨c, (partner x).1⟩ := by
    have h1 := necks_pair X.hB X.𝓕.𝔅 i
    obtain ⟨c, x, h2, h3⟩ := mem_nodes_sigma.1 (h1 ▸ i.2)
    cases β
    · exact ⟨c, partner x, h3, h2.trans (congrArg (fun v : nodalPts (X.Y c) => (⟨c, v.1⟩ : X.Srf.S)) (partner_partner x).symm)⟩
    · exact ⟨c, x, h2, h3⟩
  have p1 : (X.toFam.Nk.φ (i, β)).symm u = (X.𝓕.𝔅.chart (RawEnd.pt (.inl ⟨c, x⟩ : RawEnd X.B))).symm u := congrArg (fun v => (X.𝓕.𝔅.chart v).symm u) q1
  have p2 : (X.toFam.Nk.φ (i, !β)).symm v = (X.𝓕.𝔅.chart (RawEnd.pt (.inl ⟨c, partner x⟩ : RawEnd X.B))).symm v := congrArg (fun w => (X.𝓕.𝔅.chart w).symm v) q2
  rw [p1] at e1
  rw [p2]
  have d1 : (X.𝓕.𝔅.chart (RawEnd.pt (.inl ⟨c, x⟩ : RawEnd X.B))).symm u ∈ (rawDiscs S Γf (τ₀, X.center)).D (.inl ⟨c, x⟩) := (mem_discsAt_iff RawEnd.pt_mem).2 ⟨u, hu, rfl⟩
  have d2 : (X.𝓕.𝔅.chart (RawEnd.pt (.inl ⟨c, partner x⟩ : RawEnd X.B))).symm v ∈ (rawDiscs S Γf (τ₀, X.center)).D (.inl ⟨c, partner x⟩) := (mem_discsAt_iff RawEnd.pt_mem).2 ⟨v, hv, rfl⟩
  by_cases hxo : (.inl ⟨c, x⟩ : RawEnd X.B) ∈ 𝔛.outer
  · exact absurd ((e1.2 _ hxo d1).trans_eq (congrArg norm (rawDiscs_symm _ hu.le))) (lt_asymm (hs'' _ _ hsmall))
  · exact (disc_subset_zone' (S := S) h𝔇 h0 hxo d1 e1.1).2 d2

/-- The parameters of a point in a neck. -/
theorem neck_estimate {s' s t t' ℓ : ℝ} (hs' : 0 < s') (hlen : 2 * (1 + |Real.log s'| / (2 * Real.pi)) + 2 < ℓ) (hm : ℓ - s < ℓ / 2 + 1) (s1 : 0 < s) (hs2 : s < ℓ) : ‖expPolar (s, t)‖ < s' ∧ ‖expPolar (s, t)‖ < 1 ∧ ‖expPolar (ℓ - s, t')‖ < 1 := by
  simp only [GWMemoir.norm_expPolar]
  refine ⟨?_, Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos]), Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])⟩
  rw [← Real.lt_log_iff_exp_lt hs']
  have h1 := neg_abs_le (Real.log s')
  have h2 : 1 + |Real.log s'| / (2 * Real.pi) < s := by linarith
  have h3 : 2 * Real.pi * (1 + |Real.log s'| / (2 * Real.pi)) = 2 * Real.pi + |Real.log s'| := by field_simp
  have h4 : 2 * Real.pi * (1 + |Real.log s'| / (2 * Real.pi)) < 2 * Real.pi * s := mul_lt_mul_of_pos_left h2 (by positivity)
  nlinarith [Real.pi_pos]

/-- A point `(ℓ - s, t')` in the half of a neck of length `ℓ`. -/
theorem lt_of_mem_mid {N : Type} [Fintype N] {X₀ : NodedSurface} {W : EndSystem X₀} (Nk : W.Necks N) {a : N → ℂ} {i : N} (hi : a i ≠ 0) {β : Bool} {p : ℝ × ℝ} (h : (Nk.φ (i, β)).symm (expPolar p) ∈ Nk.mid a) : p.1 < glLength (a i) / 2 + 1 := by
  by_contra hcon
  refine h i hi β ⟨expPolar p, mem_closedBall_zero_iff.2 ?_, rfl⟩
  rw [GWMemoir.norm_expPolar]
  exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos, not_lt.1 hcon])

/-- The other representatives, for one parameter. -/
theorem zone_partner (h𝔇 : PieceDiscs 𝔛 D Γf Γf') (h0 : ∀ c, rawPar S (τ₀, X.center) c ∈ OΛ c) {s' : ℝ} (hs' : 0 < s') (hs'' : ∀ x : RawEnd X.B, ∀ ζ : ℂ, ‖ζ‖ < s' → ‖rawMap Γf D (rawPar S (τ₀, X.center)) x ζ‖ < r')
    (hlen : ∀ i, hatPar z.2.1 i ≠ 0 → 2 * (1 + |Real.log s'| / (2 * Real.pi)) + 2 < glLength (hatPar z.2.1 i)) (hz : X.toFam.Nice z.2) {y₂ y' : X.Srf.S} (e1 : y₂ ∈ 𝔛.zone' Γf S b 𝔛.outer (τ₀, X.center) r')
    (e2 : y₂ ∈ (X.toFam.side z.2 hz).dom) (hy' : y' ∈ (X.toFam.side z.2 hz).mid) (hπ : X.toFam.pr z.2 y₂ = X.toFam.pr z.2 y') : y' ∈ 𝔛.zone' Γf S b 𝔛.outer (τ₀, X.center) r' := by
  rcases (X.toFam.side z.2 hz).G.inj y₂ e2 y' ((X.toFam.side z.2 hz).mid_subset hy') hπ with h | ⟨i, hi, β, s, t, s1, s2, p1, p2⟩
  · exact h ▸ e1
  have p1' : y₂ = (X.toFam.Nk.φ (i, β)).symm (expPolar (s, t)) := p1
  have p2' : y' = (X.toFam.Nk.φ (i, !β)).symm (expPolar (glLength (hatPar z.2.1 i) - s, glTwist (hatPar z.2.1 i) - t)) := p2
  have hm := lt_of_mem_mid X.toFam.Nk (a := hatPar z.2.1) hi (p2' ▸ hy')
  obtain ⟨g1, g2, g3⟩ := neck_estimate (t := t) (t' := glTwist (hatPar z.2.1 i) - t) hs' (hlen i hi) hm s1 s2
  rw [p2']
  exact zone_neck (S := S) h𝔇 h0 hs'' g2 g3 g1 (p1' ▸ e1)

/-- **The other representatives**: if a point in the zone for `r'` has the same class as `y'`, and `y'` lies in the half of the necks, then `y'` lies in the zone too, for all `z` near `(τ₀, centre)`. -/
theorem eventually_zone_partner (h𝔇 : PieceDiscs 𝔛 D Γf Γf') (b : K) (hr' : 0 < r') : ∀ᶠ z : Λ × X.Sp 0 in 𝓝 (τ₀, X.center), ∀ (hz : X.toFam.Nice z.2) (y₂ y' : X.Srf.S), y₂ ∈ 𝔛.zone' Γf S b 𝔛.outer (τ₀, X.center) r' → y₂ ∈ (X.toFam.side z.2 hz).dom →
    y' ∈ (X.toFam.side z.2 hz).mid → X.toFam.pr z.2 y₂ = X.toFam.pr z.2 y' → y' ∈ 𝔛.zone' Γf S b 𝔛.outer (τ₀, X.center) r' := by
  have h0 : ∀ c, rawPar S (τ₀, X.center) c ∈ OΛ c := (eventually_rawPar_mem S).self_of_nhds
  have hgm := isDiscMap_raw (𝓕 := X.𝓕) (D := D) Γf Γf' h0 h𝔇.inv
  have hf := finite_rawEnd (X := X)
  obtain ⟨s', hs', hs''⟩ : ∃ s > 0, ∀ x : RawEnd X.B, ∀ ζ : ℂ, ‖ζ‖ < s → ‖rawMap Γf D (rawPar S (τ₀, X.center)) x ζ‖ < r' := by
    have h1 : ∀ x : RawEnd X.B, ∀ᶠ ζ in 𝓝 (0 : ℂ), ‖rawMap Γf D (rawPar S (τ₀, X.center)) x ζ‖ < r' := fun x => by
      have h2 := ((hgm x).cont.norm.tendsto 0)
      rw [(hgm x).zero, norm_zero] at h2
      exact h2.eventually (gt_mem_nhds hr')
    obtain ⟨s, a1, a2⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 h1)
    exact ⟨s, a1, fun x ζ hζ => a2 (by rwa [dist_zero_right]) x⟩
  filter_upwards [eventually_long (X := X) (τ₀ := τ₀) (2 * (1 + |Real.log s'| / (2 * Real.pi)) + 2)] with z a3 hz y₂ y' e1 e2 hy' hπ
  exact zone_partner (S := S) h𝔇 h0 hs' hs'' a3 hz e1 e2 hy' hπ

/-- **The points `y'` with `Θ_r(w) = [y']`.** Let `w` lie in the zone for `r`, in the part which is used for the radius `R`, and let `y'` lie in the half of the necks. Then `y'` lies in the zone for `r' < r`, for all `z` near `(τ₀, centre)`. -/
theorem eventually_rep_mem (h𝔇 : PieceDiscs 𝔛 D Γf Γf') (b : K) : ∃ R₁ > 0, ∀ R ≤ R₁, ∀ r r' : ℝ, 0 < r' → r' < r → r ≤ 1 → ∀ᶠ z in 𝓝 (τ₀, X.center), ∀ (hz : X.toFam.Nice z.2), ∀ w ∈ 𝔛.zone Γf S b 𝔛.outer (τ₀, X.center) r,
    w ∈ (rawPairs X.B (rawConst S z)).dom (rawDiscs S Γf z) R univ → ∀ y' ∈ (X.toFam.side z.2 hz).mid, (∀ y₂, RawTo S z w y₂ → X.toFam.pr z.2 y₂ = X.toFam.pr z.2 y') → y' ∈ 𝔛.zone' Γf S b 𝔛.outer (τ₀, X.center) r' := by
  obtain ⟨R₁, hR₁, h1⟩ := exists_zoneRep (S := S) h𝔇 b
  refine ⟨R₁, hR₁, fun R hRR r r' hr' hrr hr1 => ?_⟩
  filter_upwards [h1 R hRR r r' hr' hrr hr1, eventually_zone_partner (S := S) h𝔇 b hr'] with z a1 a2 hz w hw hwd y' hy' he
  obtain ⟨y₂, e1, e2, e3⟩ := a1 hz w hw hwd
  exact a2 hz y₂ y' e1 e2 hy' (he y₂ e3)

end PieceInput

end SFT.Perturbation
