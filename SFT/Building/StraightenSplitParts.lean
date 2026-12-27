import SFT.Building.StraightenSplitKept
import SFT.Building.StraightenSplitQuot

/-!
# Decomposition of glued surfaces, 12: the pieces of a glued building

Source: Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8, 12 and 13; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder,
*Compactness results in symplectic field theory*, 4 and 7.

The surface `⨆ Y_c` of a building `B` contains the surfaces of the buildings `C_b` by the embeddings `e_b`; the other components are trivial cylinders. `Θ` is the gluing of `⨆ Y_c` at all nodal pairs.

* `HolCurve`: holomorphic maps from `ℂ`.
* `freePts`: the free punctures of the pieces, as points of `⨆ β_b`.
* `map_nhds_pieceProj`: the projection onto `(⨆ β_b) ⊕ ⨆ Y_c` is open and continuous on its domain.
* **`exists_partGluing`**: the surface which is glued by `Θ` is glued from the surfaces of the pieces at their free punctures.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily

/-! ## 1. Holomorphic maps from `ℂ` -/

section Curve

variable {M M' : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] [TopologicalSpace M'] [ChartedSpace E2 M'] [IsManifold 𝓘(ℝ, E2) ∞ M']

/-- **`g : ℂ → M` is holomorphic at `t`.** -/
def HolCurve (k : AlmostComplexStructure E2 M) (g : ℂ → M) (t : ℂ) : Prop :=
  ∃ T : ℂ →L[ℝ] E2, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) g t T ∧ ∀ v : ℂ, T (Complex.I * v) = k.J (g t) (T v)

theorem HolCurve.continuousAt {k : AlmostComplexStructure E2 M} {g : ℂ → M} {t : ℂ} (h : HolCurve k g t) : ContinuousAt g t := h.choose_spec.1.continuousAt

theorem HolCurve.comp {k : AlmostComplexStructure E2 M} {k' : AlmostComplexStructure E2 M'} {g : ℂ → M} {H : M' → ℂ} {p : M'} (h : HolCurve k g (H p)) (hH : HolFun k' H p) : Intertwines k' k (fun q => g (H q)) p := by
  obtain ⟨T, h1, h2⟩ := h
  obtain ⟨T', h3, h4⟩ := hH
  exact ⟨T ∘L T', h1.comp p h3, fun v => by rw [ContinuousLinearMap.comp_apply, h4, h2]; rfl⟩

theorem Intertwines.continuousAt' {k : AlmostComplexStructure E2 M} {k' : AlmostComplexStructure E2 M'} {f : M → M'} {p : M} (h : Intertwines k k' f p) : ContinuousAt f p := h.choose_spec.1.continuousAt

end Curve

section Main

variable {E₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E₀ Q] [IsManifold 𝓘(ℝ, E₀) ∞ Q] {n : ℕ} {H : StableHamiltonian E₀ Q n}
  {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {k : ℕ} {δ₀ : OrbitsStar H → ℝ} {𝔅 : BuildingDisks B}
  {K : Type} [Finite K] {I' : K → Type} [∀ b, Finite (I' b)] {Y' : ∀ b, I' b → NodalSurface 0} {C : ∀ b, BuildingData H (NodedSurface.sigma (Y' b))} {k' : K → ℕ} {δ₁ : K → OrbitsStar H → ℝ}
  {e : ∀ b, (NodedSurface.sigma (Y' b)).S → (NodedSurface.sigma Y).S} (hC : ∀ b, (C b).IsBuilding (k' b) (δ₁ b)) (hR : ∀ b, (C b).IsRestr B (e b)) (hI : ∀ b, IsEmpty (IfacePair (C b)))
  {𝔅' : ∀ b, BuildingDisks (C b)} (a : ∀ b, MultiPar (Y' b)) {j : ∀ b c, AlmostComplexStructure E2 (Y' b c).S} (hj : ∀ b c, ((𝔅' b).𝒟 c).AgreesOn (j b c))

variable (𝔅') in
/-- The disjoint union of the surfaces of the pieces. -/
abbrev PartSurf : Type := Σ b, (MultiDisks.glued (𝔅' b).𝒟 (a b) (hj b)).S

variable (C 𝔅') in
/-- **The free punctures of the pieces.** -/
def freePts : Set (PartSurf 𝔅' a hj) := {w | ∃ b, ∃ y ∈ (C b).neg ∪ (C b).pos, w = ⟨b, MultiDisks.proj (𝔅' b).𝒟 (a b) (hj b) y⟩}

/-! ## 2. The projection -/

theorem isClopen_offPieces (hR : ∀ b, (C b).IsRestr B (e b)) : IsClopen {y : (NodedSurface.sigma Y).S | ∀ b, y ∉ range (e b)} := by
  have h : {y : (NodedSurface.sigma Y).S | ∀ b, y ∉ range (e b)} = ⋂ b, (range (e b))ᶜ := by ext y; simp
  rw [h]
  exact isClopen_iInter_of_finite fun b => (hR b).emb.isClopen_range.compl

variable (hinj : Injective fun x : Σ b, (NodedSurface.sigma (Y' b)).S => e x.1 x.2)
include hR hinj

/-- **The projection is open and continuous** at the points of the pieces which are used, and at the points off the pieces. -/
theorem map_nhds_pieceProj {p : (NodedSurface.sigma Y).S} (hp : ∀ b y, e b y = p → y ∈ MultiDisks.dom (𝔅' b).𝒟 (a b)) : (𝓝 p).map (pieceProj e 𝔅' a hj) = 𝓝 (pieceProj e 𝔅' a hj p) := by
  by_cases h : ∀ b, p ∉ range (e b)
  · have h1 : pieceProj e 𝔅' a hj =ᶠ[𝓝 p] Sum.inr := by
      filter_upwards [(isClopen_offPieces hR).isOpen.mem_nhds h] with q hq using pieceProj_of_notMem a hj hq
    rw [map_congr h1, pieceProj_of_notMem a hj h]
    exact IsOpenEmbedding.inr.map_nhds_eq p
  · push Not at h
    obtain ⟨b, y, rfl⟩ := h
    rw [pieceProj_apply a hj hinj, ← (hR b).emb.emb.map_nhds_eq y, Filter.map_map]
    have h1 : pieceProj e 𝔅' a hj ∘ e b = (Sum.inl ∘ Sigma.mk b) ∘ MultiDisks.proj (𝔅' b).𝒟 (a b) (hj b) := funext fun q => pieceProj_apply a hj hinj b q
    rw [h1, ← Filter.map_map, MultiDisks.map_nhds_proj (hj b) (hp b y rfl)]
    exact (IsOpenEmbedding.inl.comp (IsOpenEmbedding.sigmaMk (σ := fun b => (MultiDisks.glued (𝔅' b).𝒟 (a b) (hj b)).S) (i := b))).map_nhds_eq _

/-! ## 3. The pieces -/

omit hinj in
include hC hI in
/-- An end which lies on a piece and is not an inner end comes from a free puncture of the piece. -/
theorem exists_free_of_pt (hB : B.IsBuilding k δ₀) {x : RawEnd B} (hx : x ∉ innerEnds hC hR hI) {b : K} {y : (NodedSurface.sigma (Y' b)).S} (h : e b y = x.pt) : y ∈ (C b).neg ∪ (C b).pos := by
  have hp : y ∈ (C b).punct → y ∈ (C b).neg ∪ (C b).pos := by
    rintro ((h | ⟨z, h⟩) | (h | ⟨z, h⟩))
    · exact Or.inr h
    · exact ((hI b).false ⟨(_, _), h⟩).elim
    · exact Or.inl h
    · exact ((hI b).false ⟨(_, _), h⟩).elim
  rcases x.pt_mem with h1 | h1
  · exact hp (((hR b).punct y).1 (h ▸ h1))
  · have h2 : y ∈ (C b).special := ((hR b).special y).1 (h ▸ Or.inr h1)
    rcases h2 with ((h2 | h2) | h2) | h2
    · exact Or.inl h2
    · exact (Set.disjoint_left.1 hB.free_nodal (Or.inl (Or.inr (((hR b).mark y).2 h2))) (h ▸ h1)).elim
    · exact Or.inr h2
    · refine (hx ⟨b, ⟨y.1, y.2, mem_nodalPts_sigma.1 h2⟩, RawEnd.pt_injective hB ?_⟩).elim
      rw [RawEnd.pt_map]; exact h

omit hR hinj [Finite I] [Finite K] [∀ b, Finite (I' b)] in
theorem HolFun.div_real {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] {κ : AlmostComplexStructure E2 M} {f : M → ℂ} {p : M} (h : HolFun κ f p) (a : ℂ) (ρ : ℝ) : HolFun κ (fun q => a * (f q / ρ)) p :=
  h.comp (g := fun z => a * (z / ρ)) (by fun_prop)

/-- **The pieces of a glued building.** `Θ` is the gluing of the surface of `B` at all nodal pairs, for the coordinates `g_x(z_x)` in the discs of `B`, onto the surface `X₁`. The components of `B` which do not belong to a piece are the cylinders `𝒵_i`. For smaller discs `{|g_x| < ρ}`, `X₁` is glued from the
surfaces `β_b` of the pieces at their free punctures: `Θ'` is holomorphic, is `Θ` on the pieces as long as this is defined, and is onto up to components which are trivial cylinders. The ends which are not glued are punctures of `X₁`, and are joined by chains (`J`).
Let `Ω_f` be the coordinates `g_f(z_f)/ρ` of the free punctures `f`, as functions near `Θ(f)`. If an end `w` which is not glued is mapped to `Θ(f)`, then `Ω_f ∘ Θ'` is a multiple of the coordinate at `w`.
The ends which are paired do not depend on the constants (`EndPairs.paired`), and in the discs `Θ'` is given by the representatives `repAll`, which lie in the domain of `Θ`. -/
theorem exists_partGluing [Nonempty (PartSurf 𝔅' a hj)] {ι : Type} (hB : B.IsBuilding k δ₀) (hD : ∀ b, DiscRestr (𝔅' b) 𝔅 (e b)) {g : RawEnd B → ℂ → ℂ} {c : ∀ c, (Y c).nodes → ℂ} (hg : ∀ x ∈ innerEnds hC hR hI, ∀ z, ‖z‖ < 1 → g x z = z) (hgm : ∀ x, IsDiscMap (g x))
    (hca : ∀ b c' (x' : nodalPts (Y' b c')) i (x : nodalPts (Y i)), e b ⟨c', x'.1⟩ = ⟨i, x.1⟩ → c i (nodeOf x) = (a b c').at' x') {r ρ : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    {X₁ : NodedSurface} {Θ : (NodedSurface.sigma Y).S → X₁.S} (G : IsEndGluing (r * ρ) univ (discsAt 𝔅 RawEnd.pt g) (rawPairs B c) Θ univ) {jM : ∀ c, AlmostComplexStructure E2 (Y c).S}
    (hΘ : ∀ p ∈ (rawPairs B c).dom (discsAt 𝔅 RawEnd.pt g) (r * ρ) univ, Intertwines (sigmaACS jM) X₁.j Θ p) (hej : ∀ b y, Intertwines (sigmaACS (j b)) (sigmaACS jM) (e b) y)
    (hhol : ∀ x ∉ innerEnds hC hR hI, ∀ p ∈ (discsAt 𝔅 RawEnd.pt g).D x, ‖(discsAt 𝔅 RawEnd.pt g).h x p‖ < r * ρ → HolFun (sigmaACS jM) ((discsAt 𝔅 RawEnd.pt g).h x) p)
    {𝒵 : CylFamily (NodedSurface.sigma Y).S (RawEnd B) ι} {up : RawEnd B → Prop} {ℓ : RawEnd B → ℤ} {l : List ι} (hK : CylHypFree univ ((discsAt 𝔅 RawEnd.pt g).scale ρ) (((rawPairs B c).scaleBy ρ).without (innerEnds hC hR hI)) (range Sum.inr) 𝒵 up ℓ l)
    (hcov : (⋃ i ∈ l, 𝒵.C i) = {y | ∀ b, y ∉ range (e b)}) (hCl : ∀ i ∈ l, IsClopen (𝒵.C i)) (hCc : ∀ i ∈ l, IsPreconnected (𝒵.C i)) (hg₁ : ∀ i ∈ l, ∀ t, HolCurve (sigmaACS jM) (𝒵.g₁ i) t) (hg₂ : ∀ i ∈ l, ∀ t, HolCurve (sigmaACS jM) (𝒵.g₂ i) t)
    {J : X₁.S → X₁.S → Prop} (hJ : Equivalence J) {Pu Tr Nt : Set X₁.S} (hTr : ∀ t t', t ∈ Pu → t' ∈ Pu → t ≠ t' → t' ∈ connectedComponent t → t ∈ Tr → J t t')
    (hj₁ : ∀ i (x : nodalPts (Y i)), (.inl ⟨i, x⟩ : RawEnd B) ∉ innerEnds hC hR hI → c i (nodeOf x) = 0 → Θ ⟨i, x.1⟩ ∈ Pu ∧ J (Θ ⟨i, x.1⟩) (Θ ⟨i, (partner x).1⟩)) (hjT : ∀ t, Disjoint (connectedComponent t) Nt → t ∈ Tr)
    (hjN : ∀ t ∈ Nt, ∃ b y, e b y ∈ (rawPairs B c).dom (discsAt 𝔅 RawEnd.pt g) (r * ρ) univ ∧ Θ (e b y) = t) (hjF : ∀ f : FreePunct B, Θ f.1 ∈ Pu)
    {𝔇W : EndDiscs (PartSurf 𝔅' a hj) (PartSurf 𝔅' a hj)} (hDW : ∀ b y (_ : y ∈ (C b).neg ∪ (C b).pos) (x : RawEnd B), e b y = x.pt → 𝔇W.D ⟨b, MultiDisks.proj (𝔅' b).𝒟 (a b) (hj b) y⟩ = {w | ∃ q, w = ⟨b, MultiDisks.proj (𝔅' b).𝒟 (a b) (hj b) q⟩ ∧ e b q ∈ (discsAt 𝔅 RawEnd.pt g).D x ∧ ‖(discsAt 𝔅 RawEnd.pt g).h x (e b q)‖ < ρ})
    (hhW : ∀ b y (_ : y ∈ (C b).neg ∪ (C b).pos) (x : RawEnd B), e b y = x.pt → ∀ q, e b q ∈ (discsAt 𝔅 RawEnd.pt g).D x → ‖(discsAt 𝔅 RawEnd.pt g).h x (e b q)‖ < ρ →
      𝔇W.h ⟨b, MultiDisks.proj (𝔅' b).𝒟 (a b) (hj b) y⟩ ⟨b, MultiDisks.proj (𝔅' b).𝒟 (a b) (hj b) q⟩ = (discsAt 𝔅 RawEnd.pt g).h x (e b q) / ρ)
    {Ω : FreePunct B → X₁.S → ℂ} (hΩ : ∀ f : FreePunct B, ∀ᶠ p in 𝓝 f.1, Ω f (Θ p) = ((discsAt 𝔅 RawEnd.pt g).scale ρ).h (.inr f) p) :
    ∃ (𝔓W : EndPairs (PartSurf 𝔅' a hj)) (Θ' : PartSurf 𝔅' a hj → X₁.S) (R' : Set X₁.S), 𝔓W.A ⊆ freePts C 𝔅' a hj ∧ 𝔇W.IsDiscs univ (freePts C 𝔅' a hj) ∧ IsEndGluing r univ 𝔇W 𝔓W Θ' R' ∧ (∀ t ∉ R', t ∈ Tr) ∧
      (∀ m : ℝ, 0 ≤ m → m ≤ 1 → (∀ i x, ‖c i x‖ ≤ m * ρ ^ 2) → ∀ w, ‖𝔓W.c w‖ ≤ m) ∧
      (∀ b y, e b y ∈ (rawPairs B c).dom (discsAt 𝔅 RawEnd.pt g) (r * ρ) univ → (⟨b, MultiDisks.proj (𝔅' b).𝒟 (a b) (hj b) y⟩ : PartSurf 𝔅' a hj) ∈ 𝔓W.dom 𝔇W r univ ∧ Θ' ⟨b, MultiDisks.proj (𝔅' b).𝒟 (a b) (hj b) y⟩ = Θ (e b y)) ∧
      (∀ b ζ, (⟨b, ζ⟩ : PartSurf 𝔅' a hj) ∈ 𝔓W.dom 𝔇W r univ → Intertwines (MultiDisks.glued (𝔅' b).𝒟 (a b) (hj b)).j X₁.j (fun ζ => Θ' ⟨b, ζ⟩) ζ) ∧
      (∀ w ∈ 𝔓W.A, 𝔓W.c w = 0 → Θ' w ∈ Pu ∧ J (Θ' w) (Θ' (𝔓W.σ w))) ∧
      (∀ w ∈ freePts C 𝔅' a hj, w ∉ 𝔓W.A → Θ' w ∈ Pu ∧ ∃ f : FreePunct B, J (Θ' w) (Θ f.1)) ∧
      (∀ f : FreePunct B, (∃ w ∈ freePts C 𝔅' a hj, w ∉ 𝔓W.A ∧ J (Θ' w) (Θ f.1)) ∨ ∃ f' : FreePunct B, f' ≠ f ∧ J (Θ f.1) (Θ f'.1)) ∧
      (∀ w ∈ freePts C 𝔅' a hj, w ∉ 𝔓W.A → ∀ f : FreePunct B, Θ' w = Θ f.1 → ∃ κ : ℂ, ∀ᶠ ζ in 𝓝 w, Ω f (Θ' ζ) = κ * 𝔇W.h w ζ) ∧
      (∀ b, ∀ y ∈ (C b).neg ∪ (C b).pos, ∀ x : RawEnd B, e b y = x.pt → ((⟨b, MultiDisks.proj (𝔅' b).𝒟 (a b) (hj b) y⟩ : PartSurf 𝔅' a hj) ∈ 𝔓W.A ↔ x ∈ (((rawPairs B c).scaleBy ρ).without (innerEnds hC hR hI)).paired 𝒵 (range Sum.inr) l)) ∧
      ∀ b, ∀ y ∈ (C b).neg ∪ (C b).pos, ∀ x : RawEnd B, e b y = x.pt → ∀ q, e b q ∈ ((discsAt 𝔅 RawEnd.pt g).scale ρ).D x → (⟨b, MultiDisks.proj (𝔅' b).𝒟 (a b) (hj b) q⟩ : PartSurf 𝔅' a hj) ∈ 𝔓W.dom 𝔇W r univ →
        ∃ p' ∈ (rawPairs B c).dom (discsAt 𝔅 RawEnd.pt g) (r * ρ) univ, repAll ((((rawPairs B c).scaleBy ρ).without (innerEnds hC hR hI)).plus (range Sum.inr)) ((discsAt 𝔅 RawEnd.pt g).scale ρ).plus r 𝒵.plus l (Sum.inl (e b q)) = Sum.inl p' ∧
          Θ' ⟨b, MultiDisks.proj (𝔅' b).𝒟 (a b) (hj b) q⟩ = Θ p' := by
  classical
  have hrρ : 0 < r * ρ := mul_pos hr hρ
  have hrρ1 : r * ρ ≤ 1 := mul_le_one₀ hr1 hρ.le hρ1
  have hcl : ∀ i x, ‖c i x‖ < (r * ρ) ^ 2 := fun i x => by
    obtain ⟨y, hy⟩ : ∃ y : nodalPts (Y i), nodeOf y = x := ⟨_, (exists_nodeOf x).choose_spec⟩
    rw [← hy]; exact G.pairs.c_lt (.inl ⟨i, y⟩) ⟨_, rfl⟩
  have Kπ := isEndGluing_pieces hC hR hI a hj hB hD hinj hg hrρ hrρ1 hcl hca
  have G' := G.scale hr hr1 hρ hρ1
  have Kπ' : IsEndGluing r univ ((discsAt 𝔅 RawEnd.pt g).scale ρ) (((rawPairs B c).scaleBy ρ).only (innerEnds hC hR hI)) (pieceProj e 𝔅' a hj) (range Sum.inl ∪ Sum.inr '' {y | ∀ b, y ∉ range (e b)}) := Kπ.scale hr hr1 hρ hρ1
  have hdisc := isDiscs_discsAt (𝔅 := 𝔅) (RawEnd.pt_mem (B := B)) (RawEnd.pt_injective hB) hgm
  have hcent := isCentre_discsAt (𝔅 := 𝔅) (RawEnd.pt_mem (B := B)) hgm
  have hAF : ((rawPairs B c).scaleBy ρ).A ∪ range Sum.inr = univ := eq_univ_of_forall fun x => by rcases x with x | x; exacts [Or.inl ⟨x, rfl⟩, Or.inr ⟨x, rfl⟩]
  have hdisc' : ((discsAt 𝔅 RawEnd.pt g).scale ρ).IsDiscs univ (((rawPairs B c).scaleBy ρ).A ∪ range Sum.inr) := hAF ▸ hdisc.scale hρ hρ1
  have hcent' : ((discsAt 𝔅 RawEnd.pt g).scale ρ).IsCentre (((rawPairs B c).scaleBy ρ).A ∪ range Sum.inr) RawEnd.pt := hAF ▸ hcent.scale hρ
  have htop' : ((discsAt 𝔅 RawEnd.pt g).scale ρ).IsTop (((rawPairs B c).scaleBy ρ).A ∪ range Sum.inr) := hAF ▸ (isTop_discsAt (𝔅 := 𝔅) (RawEnd.pt_mem (B := B)) (RawEnd.pt_injective hB) hgm).scale hρ hρ1
  have hdomS : ((rawPairs B c).scaleBy ρ).dom ((discsAt 𝔅 RawEnd.pt g).scale ρ) r univ = (rawPairs B c).dom (discsAt 𝔅 RawEnd.pt g) (r * ρ) univ := EndPairs.dom_scale hr hr1 hρ G.pairs.c_lt
  have hin : innerEnds hC hR hI ⊆ (rawPairs B c).A := by
    rintro _ ⟨b, x', rfl⟩
    obtain ⟨i, x, -, h2, -⟩ := RawEnd.map_inl (hC b) (hR b) (hI b) hB x'.2
    exact ⟨_, h2.symm⟩
  have hFA : Disjoint ((rawPairs B c).scaleBy ρ).A (range Sum.inr) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨y, h⟩; cases h
  -- the inner discs lie on the pieces
  have hfE : Finite (RawEnd B) := by
    have : Finite (FreePunct B) := (hB.finite_neg.union hB.finite_pos).to_subtype
    infer_instance
  have hDs : ∀ b (x : RawEnd (C b)), (discsAt 𝔅 RawEnd.pt g).D (x.map (hC b) (hR b) (hI b)) ⊆ range (e b) := fun b x y hy => by
    rw [mem_discsAt_iff RawEnd.pt_mem, RawEnd.pt_map] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    rw [← hD b x.pt x.pt_mem z (mem_closedBall_zero_iff.2 hz.le)]
    exact mem_range_self _
  have hBC : ∀ i ∈ l, ∀ x ∈ innerEnds hC hR hI, Disjoint (((discsAt 𝔅 RawEnd.pt g).scale ρ).D x) (𝒵.C i) := by
    rintro i hi _ ⟨b, x', rfl⟩
    refine Set.disjoint_left.2 fun p hp hpC => ?_
    have h1 : p ∈ {y | ∀ b, y ∉ range (e b)} := hcov ▸ mem_iUnion₂.2 ⟨i, hi, hpC⟩
    exact h1 b (hDs b _ hp.1)
  -- the points of the pieces which are used
  have hpd : ∀ p ∈ (((rawPairs B c).scaleBy ρ).only (innerEnds hC hR hI)).dom ((discsAt 𝔅 RawEnd.pt g).scale ρ) r univ, ∀ b y, e b y = p → y ∈ MultiDisks.dom (𝔅' b).𝒟 (a b) := by
    rintro _ hp b y rfl
    rw [MultiDisks.mem_dom_iff_pt]
    rintro c' x w h0 hw rfl
    obtain ⟨i, x₀, h1, h2, -⟩ := RawEnd.map_inl (hC b) (hR b) (hI b) hB x
    have hw1 : ‖w‖ < 1 := hw.trans_lt ((a b c').norm_lt x)
    have h3 : e b ⟨c', ((𝔅' b).𝒟 c').pt x w⟩ = (𝔅.chart (RawEnd.pt (.inl ⟨i, x₀⟩ : RawEnd B))).symm w := by
      have h4 := hD b ⟨c', x.1⟩ (Or.inr (mem_nodalPts_sigma.2 x.2)) w (mem_closedBall_zero_iff.2 hw1.le)
      rw [symm_rawEnd (hC b), h1] at h4; exact h4
    have hmem : (.inl ⟨i, x₀⟩ : RawEnd B) ∈ innerEnds hC hR hI := ⟨b, ⟨c', x⟩, h2⟩
    have hv : (discsAt 𝔅 RawEnd.pt g).h (.inl ⟨i, x₀⟩) (e b ⟨c', ((𝔅' b).𝒟 c').pt x w⟩) = w := by rw [h3, discsAt_h RawEnd.pt_mem hw1.le]; exact hg _ hmem w hw1
    have hcx := hca b c' x i x₀ h1
    have hDm : e b ⟨c', ((𝔅' b).𝒟 c').pt x w⟩ ∈ (discsAt 𝔅 RawEnd.pt g).D (.inl ⟨i, x₀⟩) := (mem_discsAt_iff RawEnd.pt_mem).2 ⟨w, hw1, h3.symm⟩
    have hp0 : c i (nodeOf x₀) ≠ 0 := hcx ▸ h0
    have hdu := (EndPairs.dom_scale (𝔓 := (rawPairs B c).only (innerEnds hC hR hI)) (𝔇 := discsAt 𝔅 RawEnd.pt g) (U := univ) hr hr1 hρ fun x hx => G.pairs.c_lt x (hin hx)).subset hp
    have h5 := hdu.2 _ hmem hp0 hDm
    rw [hv] at h5
    have h6 : ‖c i (nodeOf x₀)‖ < r * ρ * ‖w‖ := h5
    rw [hcx] at h6
    have := h6.trans_le ((mul_le_mul_of_nonneg_right hrρ1 (norm_nonneg w)).trans_eq (one_mul _))
    exact absurd hw (not_le.2 this)
  have hπ : ∀ p ∈ (((rawPairs B c).scaleBy ρ).only (innerEnds hC hR hI)).dom ((discsAt 𝔅 RawEnd.pt g).scale ρ) r univ, (𝓝 p).map (pieceProj e 𝔅' a hj) = 𝓝 (pieceProj e 𝔅' a hj p) :=
    fun p hp => map_nhds_pieceProj hR a hj hinj (hpd p hp)
  have hN := isClopen_offPieces hR
  have hU' : IsClopen (range (Sum.inl : PartSurf 𝔅' a hj → PartSurf 𝔅' a hj ⊕ (NodedSurface.sigma Y).S) ∪ Sum.inr '' {y | ∀ b, y ∉ range (e b)}) :=
    ⟨isClosed_range_inl.union (isClosedMap_inr _ hN.isClosed), isOpen_range_inl.union (isOpenMap_inr _ hN.isOpen)⟩
  have : Nonempty (NodedSurface.sigma Y).S := by
    obtain ⟨⟨b, w⟩⟩ := (inferInstance : Nonempty (PartSurf 𝔅' a hj))
    obtain ⟨y, -, -⟩ := MultiDisks.exists_rep (hj b) w
    exact ⟨e b y⟩
  let P : (PartSurf 𝔅' a hj ⊕ (NodedSurface.sigma Y).S → X₁.S) → PartSurf 𝔅' a hj ⊕ (NodedSurface.sigma Y).S → Prop := fun Ψ s => match s with
    | .inl w => Intertwines (MultiDisks.glued (𝔅' w.1).𝒟 (a w.1) (hj w.1)).j X₁.j (fun ζ => Ψ (.inl ⟨w.1, ζ⟩)) w.2
    | .inr y => Intertwines (sigmaACS jM) X₁.j (fun y => Ψ (.inr y)) y
  have ob : ∀ b, IsOpenEmbedding fun ζ : (MultiDisks.glued (𝔅' b).𝒟 (a b) (hj b)).S => (Sum.inl ⟨b, ζ⟩ : PartSurf 𝔅' a hj ⊕ (NodedSurface.sigma Y).S) := fun b =>
    IsOpenEmbedding.inl.comp (IsOpenEmbedding.sigmaMk (σ := fun b => (MultiDisks.glued (𝔅' b).𝒟 (a b) (hj b)).S) (i := b))
  have hcongr : ∀ Ψ Ψ' : PartSurf 𝔅' a hj ⊕ (NodedSurface.sigma Y).S → X₁.S, ∀ p, Ψ' =ᶠ[𝓝 p] Ψ → P Ψ p → P Ψ' p := by
    rintro Ψ Ψ' (⟨b, ζ⟩ | y) h1 h2
    · exact Intertwines.congr h2 ((ob b).continuous.continuousAt.tendsto.eventually h1)
    · exact Intertwines.congr h2 (continuous_inr.continuousAt.tendsto.eventually h1)
  have hPc : ∀ Ψ : PartSurf 𝔅' a hj ⊕ (NodedSurface.sigma Y).S → X₁.S, ∀ p, P Ψ p → ContinuousAt Ψ p := by
    rintro Ψ (⟨b, ζ⟩ | y) h1
    · exact ((ob b).continuousAt_iff (g := Ψ)).1 (Intertwines.continuousAt' h1)
    · exact (IsOpenEmbedding.inr.continuousAt_iff (g := Ψ)).1 (Intertwines.continuousAt' (k := sigmaACS jM) h1)
  have hfin : ∀ p ∈ (((rawPairs B c).scaleBy ρ).only (innerEnds hC hR hI)).dom ((discsAt 𝔅 RawEnd.pt g).scale ρ) r univ, ∀ Φ : PartSurf 𝔅' a hj ⊕ (NodedSurface.sigma Y).S → X₁.S,
      Intertwines (sigmaACS jM) X₁.j (fun q => Φ (pieceProj e 𝔅' a hj q)) p → P Φ (pieceProj e 𝔅' a hj p) := fun p hp Φ h => by
    by_cases hpN : ∀ b, p ∉ range (e b)
    · rw [pieceProj_of_notMem a hj hpN]
      refine Intertwines.congr h ?_
      filter_upwards [hN.isOpen.mem_nhds hpN] with q hq
      rw [pieceProj_of_notMem a hj hq]
    · push Not at hpN
      obtain ⟨b, y, rfl⟩ := hpN
      rw [pieceProj_apply a hj hinj]
      refine intertwines_of_proj (hj b) (f := fun ζ => Φ (.inl ⟨b, ζ⟩)) (hpd _ hp b y rfl) ?_
      have h1 : Intertwines (sigmaACS (j b)) X₁.j (fun q => Φ (pieceProj e 𝔅' a hj (e b q))) y := Intertwines.comp (χ := fun q => Φ (pieceProj e 𝔅' a hj q)) (θ := e b) h (hej b y)
      exact h1.congr (Eventually.of_forall fun q => (congrArg Φ (pieceProj_apply a hj hinj b q)).symm)
  have hout : ∀ x ∈ (((rawPairs B c).scaleBy ρ).without (innerEnds hC hR hI)).A ∪ range Sum.inr, x ∉ innerEnds hC hR hI := fun x hx h => hx.elim (fun h' => h'.2 h) fun h' => Set.disjoint_left.1 hFA (hin h) h'
  have hdout : ∀ x ∈ (((rawPairs B c).scaleBy ρ).without (innerEnds hC hR hI)).A ∪ range Sum.inr, ((discsAt 𝔅 RawEnd.pt g).scale ρ).D x ⊆ (((rawPairs B c).scaleBy ρ).only (innerEnds hC hR hI)).dom ((discsAt 𝔅 RawEnd.pt g).scale ρ) r univ := fun x hx p hp =>
    ⟨mem_univ _, fun x' hx' _ hp' => absurd ((hdisc.disj x (mem_univ _) x' (mem_univ _) p hp.1 hp'.1) ▸ hx') (hout x hx)⟩
  have hNC : ∀ i ∈ l, ∀ p ∈ 𝒵.C i, ∀ b, p ∉ range (e b) := fun i hi p hp => by
    have h1 : p ∈ {y | ∀ b, y ∉ range (e b)} := hcov ▸ mem_iUnion₂.2 ⟨i, hi, hp⟩
    exact h1
  have hcv : ∀ γ : ℂ → (NodedSurface.sigma Y).S, (∀ t, HolCurve (sigmaACS jM) γ t) → (∀ t b, γ t ∉ range (e b)) → ∀ Ψ Φ : PartSurf 𝔅' a hj ⊕ (NodedSurface.sigma Y).S → X₁.S, ∀ x ∈ (((rawPairs B c).scaleBy ρ).without (innerEnds hC hR hI)).A ∪ range Sum.inr,
      ∀ m : ℂ, ∀ p ∈ ((discsAt 𝔅 RawEnd.pt g).scale ρ).D x, ‖((discsAt 𝔅 RawEnd.pt g).scale ρ).h x p‖ < r → P Ψ (pieceProj e 𝔅' a hj (γ (m * ((discsAt 𝔅 RawEnd.pt g).scale ρ).h x p))) →
      (∀ᶠ q in 𝓝 p, Φ (pieceProj e 𝔅' a hj q) = Ψ (pieceProj e 𝔅' a hj (γ (m * ((discsAt 𝔅 RawEnd.pt g).scale ρ).h x q)))) → P Φ (pieceProj e 𝔅' a hj p) := by
    intro γ hγ hγN Ψ Φ x hx m p hp hpr h1 h2
    refine hfin p (hdout x hx hp) Φ ?_
    have h3 : ‖(discsAt 𝔅 RawEnd.pt g).h x p‖ < r * ρ := by
      have h3 : ‖(discsAt 𝔅 RawEnd.pt g).h x p / (ρ : ℂ)‖ < r := hpr
      rwa [norm_div_real hρ, div_lt_iff₀ hρ] at h3
    have h4 := (hhol x (hout x hx) p hp.1 h3).div_real m ρ
    have h5 : Intertwines (sigmaACS jM) (sigmaACS jM) (fun q => γ (m * ((discsAt 𝔅 RawEnd.pt g).h x q / ρ))) p := HolCurve.comp (hγ _) h4
    have h6 : Intertwines (sigmaACS jM) X₁.j (fun y => Ψ (.inr y)) (γ (m * ((discsAt 𝔅 RawEnd.pt g).h x p / ρ))) := by
      rw [pieceProj_of_notMem a hj (hγN _)] at h1; exact h1
    have h7 : Intertwines (sigmaACS jM) X₁.j (fun q => Ψ (.inr (γ (m * ((discsAt 𝔅 RawEnd.pt g).h x q / ρ))))) p := Intertwines.comp (χ := fun y => Ψ (.inr y)) (θ := fun q => γ (m * ((discsAt 𝔅 RawEnd.pt g).h x q / ρ))) h6 h5
    refine h7.congr (h2.mono fun q hq => ?_)
    rw [pieceProj_of_notMem a hj (hγN _)] at hq; exact hq
  -- the coordinates at the free punctures
  have hptD₀ : ∀ x : RawEnd B, x.pt ∈ ((discsAt 𝔅 RawEnd.pt g).scale ρ).D x := fun x => hcent'.mem x (hAF ▸ mem_univ x)
  have hopen : ∀ x : RawEnd B, IsOpen (((discsAt 𝔅 RawEnd.pt g).scale ρ).D x) := fun x => htop'.isOpen x (hAF ▸ mem_univ x)
  have hcth : ∀ x : RawEnd B, ∀ p ∈ ((discsAt 𝔅 RawEnd.pt g).scale ρ).D x, ContinuousAt (((discsAt 𝔅 RawEnd.pt g).scale ρ).h x) p := fun x p hp => (htop'.cont x (hAF ▸ mem_univ x)).continuousAt ((hopen x).mem_nhds hp)
  have hπc : ∀ x ∈ (((rawPairs B c).scaleBy ρ).without (innerEnds hC hR hI)).A ∪ range Sum.inr, ∀ p ∈ ((discsAt 𝔅 RawEnd.pt g).scale ρ).D x, Tendsto (pieceProj e 𝔅' a hj) (𝓝 p) (𝓝 (pieceProj e 𝔅' a hj p)) := fun x hx p hp => (hπ p (hdout x hx hp)).le
  have hΩ0 : ∀ f : FreePunct B, Ω f (Θ f.1) = 0 := fun f => (hΩ f).self_of_nhds.trans (hcent'.zero (.inr f) (hAF ▸ mem_univ _))
  let Qx : (PartSurf 𝔅' a hj ⊕ (NodedSurface.sigma Y).S → X₁.S) → PartSurf 𝔅' a hj ⊕ (NodedSurface.sigma Y).S → Prop := fun Ψ s => ∀ f : FreePunct B, Ψ s = Θ f.1 →
    ∃ x ∈ (((rawPairs B c).scaleBy ρ).without (innerEnds hC hR hI)).A ∪ range Sum.inr, ∃ p ∈ ((discsAt 𝔅 RawEnd.pt g).scale ρ).D x, pieceProj e 𝔅' a hj p = s ∧
      ∃ κ : ℂ, ∀ᶠ q in 𝓝 p, Ω f (Ψ (pieceProj e 𝔅' a hj q)) = κ * ((discsAt 𝔅 RawEnd.pt g).scale ρ).h x q
  have hQcongr : ∀ Ψ Ψ' : PartSurf 𝔅' a hj ⊕ (NodedSurface.sigma Y).S → X₁.S, ∀ s, Ψ' =ᶠ[𝓝 s] Ψ → Qx Ψ s → Qx Ψ' s := by
    intro Ψ Ψ' s h1 h2 f hf
    obtain ⟨x, hx, p, hp, rfl, κ, h3⟩ := h2 f (h1.self_of_nhds.symm.trans hf)
    exact ⟨x, hx, p, hp, rfl, κ, by
      filter_upwards [h3, (hπc x hx p hp).eventually h1] with q a1 a2
      rw [a2]; exact a1⟩
  have hQcomp : ∀ i ∈ l, ∀ (x₁ x₂ : RawEnd B) (γ γ' : ℂ → (NodedSurface.sigma Y).S) (s' : ℂ), ((discsAt 𝔅 RawEnd.pt g).scale ρ).IsCyl (𝒵.C i) x₁ x₂ γ γ' s' → Continuous γ → x₁ ≠ x₂ →
      (∀ x ∈ (((rawPairs B c).scaleBy ρ).without (innerEnds hC hR hI)).A ∪ range Sum.inr, x ≠ x₁ → x ≠ x₂ → Disjoint (((discsAt 𝔅 RawEnd.pt g).scale ρ).D x) (𝒵.C i)) →
      ∀ Ψ Φ : PartSurf 𝔅' a hj ⊕ (NodedSurface.sigma Y).S → X₁.S, ∀ x ∈ (((rawPairs B c).scaleBy ρ).without (innerEnds hC hR hI)).A ∪ range Sum.inr, ∀ m : ℂ, ∀ p ∈ ((discsAt 𝔅 RawEnd.pt g).scale ρ).D x,
      Qx Ψ (pieceProj e 𝔅' a hj (γ (m * ((discsAt 𝔅 RawEnd.pt g).scale ρ).h x p))) →
      (∀ᶠ q in 𝓝 p, Φ (pieceProj e 𝔅' a hj q) = Ψ (pieceProj e 𝔅' a hj (γ (m * ((discsAt 𝔅 RawEnd.pt g).scale ρ).h x q)))) → Qx Φ (pieceProj e 𝔅' a hj p) := by
    intro i hi x₁ x₂ γ γ' s' hcy hγ hne hoff Ψ Φ x hx m p hp h1 h2 f hf
    obtain ⟨x', hx', p', hp', h3, κ, h4⟩ := h1 f (h2.self_of_nhds.symm.trans hf)
    obtain rfl : γ (m * ((discsAt 𝔅 RawEnd.pt g).scale ρ).h x p) = p' := hK.eq_of_eq Kπ' hBC hi (hcy.mem₁ _) (hdout x' hx' hp') h3.symm
    have hcγ : Tendsto (fun q => γ (m * ((discsAt 𝔅 RawEnd.pt g).scale ρ).h x q)) (𝓝 p) (𝓝 (γ (m * ((discsAt 𝔅 RawEnd.pt g).scale ρ).h x p))) := hγ.continuousAt.tendsto.comp (tendsto_const_nhds.mul (hcth x p hp))
    by_cases a1 : x' = x₁
    · subst a1
      refine ⟨x, hx, p, hp, rfl, κ * (s' * m), ?_⟩
      filter_upwards [h2, hcγ.eventually h4, hcγ.eventually ((hopen x').mem_nhds hp')] with q b1 b2 b3
      rw [b1, b2, hcy.val₁ _ ((hcy.disc₁ _).1 b3)]; ring
    by_cases a2 : x' = x₂
    · subst a2
      have hd : Disjoint (((discsAt 𝔅 RawEnd.pt g).scale ρ).D x₁) (((discsAt 𝔅 RawEnd.pt g).scale ρ).D x') := Set.disjoint_left.2 fun q hq hq' => hne (hdisc'.disj _ (hAF ▸ mem_univ _) _ (hAF ▸ mem_univ _) q hq hq')
      obtain ⟨t0, hv⟩ := hcy.val_other hd hp'
      have hs' : s' ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hcy.one_le)
      have h5 : κ * (s' * (m * ((discsAt 𝔅 RawEnd.pt g).scale ρ).h x p)⁻¹) = 0 := by
        rw [← hv, ← h4.self_of_nhds, h3, h2.self_of_nhds.symm.trans hf]; exact hΩ0 f
      have h6 : κ = 0 := (mul_eq_zero.1 h5).resolve_right (mul_ne_zero hs' (inv_ne_zero t0))
      refine ⟨x, hx, p, hp, rfl, 0, ?_⟩
      filter_upwards [h2, hcγ.eventually h4] with q b1 b2
      rw [b1, b2, h6, zero_mul, zero_mul]
    · exact (Set.disjoint_left.1 (hoff x' hx' a1 a2) hp' (hcy.mem₁ _)).elim
  have hQbase : ∀ p ∈ ((rawPairs B c).scaleBy ρ).dom ((discsAt 𝔅 RawEnd.pt g).scale ρ) r univ, ∀ Ψ : PartSurf 𝔅' a hj ⊕ (NodedSurface.sigma Y).S → X₁.S, (∀ᶠ q in 𝓝 p, Ψ (pieceProj e 𝔅' a hj q) = Θ q) → Qx Ψ (pieceProj e 𝔅' a hj p) := by
    intro p hp Ψ h f hf
    have h1 : Θ p = Θ f.1 := h.self_of_nhds.symm.trans hf
    have hfD : f.1 ∈ ((discsAt 𝔅 RawEnd.pt g).scale ρ).D (.inr f) := hptD₀ (.inr f)
    have hnA : ∀ x ∈ ((rawPairs B c).scaleBy ρ).A, f.1 ∉ ((discsAt 𝔅 RawEnd.pt g).scale ρ).D x := fun x hx h2 => Set.disjoint_left.1 hFA hx ⟨f, hdisc'.disj _ (hAF ▸ mem_univ _) _ (hAF ▸ mem_univ _) f.1 hfD h2⟩
    have hfd : f.1 ∈ ((rawPairs B c).scaleBy ρ).dom ((discsAt 𝔅 RawEnd.pt g).scale ρ) r univ := ⟨mem_univ _, fun x hx _ h2 => absurd h2 (hnA x hx)⟩
    obtain rfl : p = f.1 := by
      rcases (G'.eq_iff p hp f.1 hfd).1 h1 with h2 | ⟨x, hx, -, -, ⟨h2, -⟩, -⟩
      · exact h2
      · exact absurd h2 (hnA _ (G'.pairs.mem x hx))
    refine ⟨.inr f, Or.inr ⟨f, rfl⟩, f.1, hfD, rfl, 1, ?_⟩
    filter_upwards [h, hΩ f] with q b1 b2
    rw [b1, b2, one_mul]
  have hne₁₂ : ∀ i ∈ l, 𝒵.e₁ i ≠ 𝒵.e₂ i := fun i hi h => hK.not_up₁ i hi (h ▸ hK.up₂ i hi)
  obtain ⟨𝔇', 𝔓', Θ₀, R', Z1, Z2, Z3, Z4, Z5, Z6, -, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15⟩ := exists_split_free hr hr1 G' hin Kπ' hFA hdisc' htop' hcent' hπ hU' isOpen_univ hK hBC hCl hCc
    (fun i hi => continuous_iff_continuousAt.2 fun t => (hg₁ i hi t).continuousAt) (fun i hi => continuous_iff_continuousAt.2 fun t => (hg₂ i hi t).continuousAt) (fun Ψ s => P Ψ s ∧ Qx Ψ s) (fun Ψ Ψ' s h1 h2 => ⟨hcongr Ψ Ψ' s h1 h2.1, hQcongr Ψ Ψ' s h1 h2.2⟩) (fun Ψ s h => hPc Ψ s h.1)
    (fun i hi Ψ Φ x hx m p hp hpr h1 h2 => ⟨hcv _ (hg₁ i hi) (fun t => hNC i hi _ ((hK.cyl i hi).mem₁ t)) Ψ Φ x hx m p hp hpr h1.1 h2,
      hQcomp i hi _ _ _ _ _ (hK.cyl i hi) (continuous_iff_continuousAt.2 fun t => (hg₁ i hi t).continuousAt) (hne₁₂ i hi) (hK.off i hi) Ψ Φ x hx m p hp h1.2 h2⟩)
    (fun i hi Ψ Φ x hx m p hp hpr h1 h2 => ⟨hcv _ (hg₂ i hi) (fun t => hNC i hi _ ((hK.cyl i hi).mem₂ t)) Ψ Φ x hx m p hp hpr h1.1 h2,
      hQcomp i hi _ _ _ _ _ (hK.cyl i hi).symm (continuous_iff_continuousAt.2 fun t => (hg₂ i hi t).continuousAt) (hne₁₂ i hi).symm (fun x hx a1 a2 => hK.off i hi x hx a2 a1) Ψ Φ x hx m p hp h1.2 h2⟩)
    (fun p hp Ψ h => ⟨hfin p ⟨mem_univ _, fun x hx => hp.2 x (hin hx)⟩ Ψ ((hΘ p (hdomS ▸ hp)).congr h), hQbase p hp Ψ h⟩) hJ hTr
    (by
      rintro _ ⟨⟨⟨i, x⟩, rfl⟩, hx⟩ h0
      refine hj₁ i x hx ?_
      have h0 : c i (nodeOf x) / (ρ : ℂ) ^ 2 = 0 := h0
      exact (div_eq_zero_iff.1 h0).resolve_right (pow_ne_zero _ (Complex.ofReal_ne_zero.2 hρ.ne')))
    (fun t _ => hjT t)
    (fun t ht => by
      obtain ⟨b, y, h1, h2⟩ := hjN t ht
      refine ⟨e b y, hdomS ▸ h1, fun h3 => ?_, h2⟩
      obtain ⟨i, hi, h4⟩ := mem_iUnion₂.1 h3
      exact hNC i hi _ h4 b ⟨y, rfl⟩)
    (by rintro _ ⟨f, rfl⟩; exact hjF f) (G'.isOpen_dom hr hr1 isOpen_univ ⟨fun x hx => htop'.isOpen x (Or.inl hx), fun x hx => htop'.isClosed x (Or.inl hx), fun x hx => htop'.cont x (Or.inl hx)⟩)
  -- the ends which lie on the pieces
  let Gd : Set (RawEnd B) := {x | x ∈ (((rawPairs B c).scaleBy ρ).without (innerEnds hC hR hI)).A ∪ range Sum.inr ∧ ∀ i ∈ l, x ≠ 𝒵.e₁ i ∧ x ≠ 𝒵.e₂ i}
  have hdoff : ∀ i ∈ l, ∀ p ∈ 𝒵.C i, pieceProj e 𝔅' a hj p = Sum.inr p := fun i hi p hp => pieceProj_of_notMem a hj (hNC i hi p hp)
  have hrange : range (Sum.inl : PartSurf 𝔅' a hj → PartSurf 𝔅' a hj ⊕ (NodedSurface.sigma Y).S) = (range Sum.inl ∪ Sum.inr '' {y | ∀ b, y ∉ range (e b)}) \ ⋃ i ∈ l, pieceProj e 𝔅' a hj '' 𝒵.C i := by
    ext s
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨Or.inl ⟨w, rfl⟩, fun h => ?_⟩
      obtain ⟨i, hi, p, hp, h1⟩ := mem_iUnion₂.1 h
      rw [hdoff i hi p hp] at h1; cases h1
    · rintro ⟨h | ⟨y, hy, rfl⟩, h2⟩
      · exact h
      · have h3 : y ∈ ⋃ i ∈ l, 𝒵.C i := hcov.symm ▸ hy
        obtain ⟨i, hi, h4⟩ := mem_iUnion₂.1 h3
        exact (h2 (mem_iUnion₂.2 ⟨i, hi, y, h4, hdoff i hi y h4⟩)).elim
  have hptD : ∀ x : RawEnd B, x.pt ∈ ((discsAt 𝔅 RawEnd.pt g).scale ρ).D x := fun x => hcent'.mem x (hAF ▸ mem_univ x)
  have hGpt : ∀ x ∈ Gd, ∃ b y, y ∈ (C b).neg ∪ (C b).pos ∧ e b y = x.pt := fun x hx => by
    by_contra hcon
    have h1 : x.pt ∈ {y | ∀ b, y ∉ range (e b)} := by
      rintro b ⟨y, hy⟩
      exact hcon ⟨b, y, exists_free_of_pt hC hR hI hB (hout x hx.1) hy, hy⟩
    rw [← hcov] at h1
    obtain ⟨i, hi, h2⟩ := mem_iUnion₂.1 h1
    exact Set.disjoint_left.1 (hK.off i hi x hx.1 (hx.2 i hi).1 (hx.2 i hi).2) (hptD x) h2
  have hGfree : ∀ b, ∀ y ∈ (C b).neg ∪ (C b).pos, ∃ x ∈ Gd, e b y = x.pt := fun b y hy => by
    have hyp : y ∈ (C b).punct := hy.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inl (Or.inl h)
    obtain ⟨x, hx⟩ := RawEnd.exists_pt (Or.inl (((hR b).punct y).2 hyp))
    have hxi : x ∉ innerEnds hC hR hI := by
      rintro ⟨b', x', rfl⟩
      rw [RawEnd.pt_map] at hx
      have h1 := @hinj ⟨b', _⟩ ⟨b, y⟩ hx
      obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h1
      have h3 := eq_of_heq h2
      exact Set.disjoint_left.1 (hC b').free_nodal (hy.elim (fun h => Or.inl (Or.inl h)) Or.inr) (h3 ▸ mem_nodalPts_sigma.2 x'.2.2)
    refine ⟨x, ⟨?_, fun i hi => ⟨?_, ?_⟩⟩, hx.symm⟩
    · rcases (hAF.symm ▸ mem_univ x : x ∈ ((rawPairs B c).scaleBy ρ).A ∪ range Sum.inr) with h | h
      exacts [Or.inl ⟨h, hxi⟩, Or.inr h]
    · rintro rfl
      exact hNC i hi _ ((hK.cyl i hi).sub₁ (hptD _)) b ⟨y, hx.symm⟩
    · rintro rfl
      exact hNC i hi _ ((hK.cyl i hi).sub₂ (hptD _)) b ⟨y, hx.symm⟩
  have hDb : ∀ b, ∀ y ∈ (C b).neg ∪ (C b).pos, ∀ x : RawEnd B, e b y = x.pt → (discsAt 𝔅 RawEnd.pt g).D x ⊆ range (e b) := fun b y hy x hx q hq => by
    rw [mem_discsAt_iff RawEnd.pt_mem, ← hx] at hq
    obtain ⟨z, hz, rfl⟩ := hq
    rw [← hD b y (Or.inl (hy.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inl (Or.inl h))) z (mem_closedBall_zero_iff.2 hz.le)]
    exact mem_range_self _
  have hne' : Nonempty (Σ b, (NodedSurface.sigma (Y' b)).S) := by
    obtain ⟨⟨b, w⟩⟩ := (inferInstance : Nonempty (PartSurf 𝔅' a hj))
    obtain ⟨y, -, -⟩ := MultiDisks.exists_rep (hj b) w
    exact ⟨⟨b, y⟩⟩
  have hGpt' : ∀ x ∈ Gd, ∃ w : Σ b, (NodedSurface.sigma (Y' b)).S, w.2 ∈ (C w.1).neg ∪ (C w.1).pos ∧ e w.1 w.2 = x.pt := fun x hx => by
    obtain ⟨b, y, h⟩ := hGpt x hx; exact ⟨⟨b, y⟩, h⟩
  choose! wx hbx hex using hGpt'
  let qp : RawEnd B → PartSurf 𝔅' a hj := fun x => if h : x ∈ Gd then ⟨(wx x).1, MultiDisks.proj (𝔅' (wx x).1).𝒟 (a (wx x).1) (hj (wx x).1) (wx x).2⟩ else Classical.arbitrary _
  have hqp : ∀ b, ∀ y ∈ (C b).neg ∪ (C b).pos, ∀ x ∈ Gd, e b y = x.pt → qp x = ⟨b, MultiDisks.proj (𝔅' b).𝒟 (a b) (hj b) y⟩ := fun b y _ x hx h => by
    have h1 := @hinj ⟨b, y⟩ (wx x) (h.trans (hex x hx).symm)
    refine (dif_pos hx).trans ?_
    exact (congrArg (fun w : Σ b, (NodedSurface.sigma (Y' b)).S => (⟨w.1, MultiDisks.proj (𝔅' w.1).𝒟 (a w.1) (hj w.1) w.2⟩ : PartSurf 𝔅' a hj)) h1).symm
  have hqπ : ∀ x ∈ Gd, Sum.inl (qp x) = pieceProj e 𝔅' a hj x.pt := fun x hx => by
    rw [← hex x hx, pieceProj_apply a hj hinj, hqp _ _ (hbx x hx) x hx (hex x hx)]
  have hGA : Gd ⊆ (((rawPairs B c).scaleBy ρ).without (innerEnds hC hR hI)).A ∪ range Sum.inr := fun x hx => hx.1
  have hA'G : 𝔓'.A ⊆ Gd := fun x hx => Z5 x hx
  -- the discs at the free punctures of the pieces
  have hWD : ∀ x ∈ Gd, 𝔇W.D (qp x) = (𝔇'.pull Sum.inl).D x := fun x hx => by
    rw [hqp _ _ (hbx x hx) x hx (hex x hx), hDW _ _ (hbx x hx) x (hex x hx)]
    ext w
    change _ ↔ Sum.inl w ∈ 𝔇'.D x
    rw [Z3 x hx.1]
    constructor
    · rintro ⟨q, rfl, h1, h2⟩
      exact ⟨e _ q, ⟨h1, h2⟩, pieceProj_apply a hj hinj _ q⟩
    · rintro ⟨p, hp, h1⟩
      obtain ⟨q, rfl⟩ := hDb _ _ (hbx x hx) x (hex x hx) hp.1
      rw [pieceProj_apply a hj hinj] at h1
      exact ⟨q, (Sum.inl_injective h1).symm, hp.1, hp.2⟩
  have hWh : ∀ x ∈ Gd, ∀ w ∈ (𝔇'.pull Sum.inl).D x, 𝔇W.h (qp x) w = (𝔇'.pull Sum.inl).h x w := fun x hx w hw => by
    have hw : Sum.inl w ∈ 𝔇'.D x := hw
    rw [Z3 x hx.1] at hw
    obtain ⟨p, hp, h1⟩ := hw
    obtain ⟨q, rfl⟩ := hDb _ _ (hbx x hx) x (hex x hx) hp.1
    have h2 := Z4 x hx.1 _ hp
    rw [h1] at h2
    rw [pieceProj_apply a hj hinj] at h1
    obtain rfl := (Sum.inl_injective h1).symm
    rw [hqp _ _ (hbx x hx) x hx (hex x hx), hhW _ _ (hbx x hx) x (hex x hx) q hp.1 hp.2]
    exact h2.symm
  have hGinj : InjOn qp Gd := fun x hx x' hx' h => by
    have h1 : pieceProj e 𝔅' a hj x.pt = pieceProj e 𝔅' a hj x'.pt := by rw [← hqπ x hx, ← hqπ x' hx', h]
    refine Z2.disj x hx.1 x' hx'.1 (pieceProj e 𝔅' a hj x.pt) ?_ ?_
    · rw [Z3 x hx.1]; exact mem_image_of_mem _ (hptD x)
    · rw [Z3 x' hx'.1, h1]; exact mem_image_of_mem _ (hptD x')
  have hfree : freePts C 𝔅' a hj = qp '' Gd := by
    ext w
    constructor
    · rintro ⟨b, y, hy, rfl⟩
      obtain ⟨x, hx, h⟩ := hGfree b y hy
      exact ⟨x, hx, hqp b y hy x hx h⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(wx x).1, (wx x).2, hbx x hx, hqp _ _ (hbx x hx) x hx (hex x hx)⟩
  have hWdiscs : 𝔇W.IsDiscs univ (freePts C 𝔅' a hj) := by
    rw [hfree]
    refine ⟨fun _ _ => subset_univ _, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ w hw; rw [hWD x hx] at hw; rw [hWh x hx w hw]; exact Z2.lt x hx.1 _ hw
    · rintro _ ⟨x, hx, rfl⟩ z hz
      obtain ⟨s, hs, h1⟩ := Z2.onto x hx.1 z hz
      obtain ⟨w, rfl⟩ : s ∈ range (Sum.inl : PartSurf 𝔅' a hj → _) := by
        rw [Z3 x hx.1] at hs
        obtain ⟨p, hp, rfl⟩ := hs
        obtain ⟨q, rfl⟩ := hDb _ _ (hbx x hx) x (hex x hx) hp.1
        rw [pieceProj_apply a hj hinj]; exact mem_range_self _
      exact ⟨w, by rw [hWD x hx]; exact hs, (hWh x hx w hs).trans h1⟩
    · rintro _ ⟨x, hx, rfl⟩ w hw w' hw' h
      rw [hWD x hx] at hw hw'
      rw [hWh x hx w hw, hWh x hx w' hw'] at h
      exact Sum.inl_injective (Z2.inj x hx.1 hw hw' h)
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ w hw hw'
      rw [hWD x hx] at hw; rw [hWD x' hx'] at hw'
      rw [Z2.disj x hx.1 x' hx'.1 _ hw hw']
  have GW := (Z1.pull_range Sum.inl_injective hrange).atPts (hGinj.mono hA'G) (𝔇' := 𝔇W) (fun x hx => hWD x (hA'G hx)) fun x hx => hWh x (hA'G hx)
  have hWdom : ∀ w, w ∈ (𝔓'.atPts qp).dom 𝔇W r univ ↔ Sum.inl w ∈ 𝔓'.dom 𝔇' r ((range Sum.inl ∪ Sum.inr '' {y | ∀ b, y ∉ range (e b)}) \ ⋃ i ∈ l, pieceProj e 𝔅' a hj '' 𝒵.C i) := fun w => by
    rw [EndPairs.dom_atPts (hGinj.mono hA'G) (𝔇' := 𝔇W) (fun x hx => hWD x (hA'G hx)) fun x hx => hWh x (hA'G hx)]
    exact EndPairs.mem_dom_pull hrange
  have hnotA : ∀ x ∈ Gd, qp x ∉ (𝔓'.atPts qp).A → x ∉ 𝔓'.A := fun x _ h h' => h ⟨x, h', rfl⟩
  have hnotA' : ∀ x ∈ Gd, x ∉ 𝔓'.A → qp x ∉ (𝔓'.atPts qp).A := by
    rintro x hx h ⟨x', h1, h2⟩
    exact h (hGinj (hA'G h1) hx h2 ▸ h1)
  refine ⟨𝔓'.atPts qp, Θ₀ ∘ Sum.inl, R', ?_, hWdiscs, GW, fun t ht => Z8 t (mem_univ t) ht, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfree]; exact image_mono hA'G
  · intro m hm hm1 hcm w
    have h1 : ∀ x, ‖𝔓'.c x‖ ≤ m := Z6 m hm hm1 (by
      rintro (x | x)
      · change ‖c x.1 (nodeOf x.2) / (ρ : ℂ) ^ 2‖ ≤ m
        rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ.le, div_le_iff₀ (pow_pos hρ 2)]
        exact hcm _ _
      · change ‖(0 : ℂ) / (ρ : ℂ) ^ 2‖ ≤ m
        rw [zero_div, norm_zero]; exact hm)
    unfold EndPairs.atPts; dsimp only
    split_ifs with h
    · exact h1 _
    · rw [norm_zero]; exact hm
  · intro b y hy
    have hy' : e b y ∉ ⋃ i ∈ l, 𝒵.C i := fun h => by
      obtain ⟨i, hi, h1⟩ := mem_iUnion₂.1 h
      exact hNC i hi _ h1 b ⟨y, rfl⟩
    have h1 := Z9 (e b y) (hdomS ▸ hy) hy'
    rw [pieceProj_apply a hj hinj] at h1
    exact ⟨(hWdom _).2 h1.1, h1.2⟩
  · intro b ζ h
    exact (Z10 _ ((hWdom _).1 h)).1
  · rintro _ ⟨x, hx, rfl⟩ h0
    rw [EndPairs.atPts_c (hGinj.mono hA'G) hx] at h0
    rw [EndPairs.atPts_σ (hGinj.mono hA'G) hx]
    have h1 := Z11 x hx h0
    rw [← hqπ x (hA'G hx), ← hqπ _ (hA'G (Z1.pairs.mem x hx))] at h1
    exact h1
  · intro w hw hwA
    rw [hfree] at hw
    obtain ⟨x, hx, rfl⟩ := hw
    have h1 := Z12 x hx.1 hx.2 (hnotA x hx hwA)
    rw [← hqπ x hx] at h1
    obtain ⟨h2, _, ⟨f, rfl⟩, h3⟩ := h1
    exact ⟨h2, f, h3⟩
  · intro f
    rcases Z13 (.inr f) ⟨f, rfl⟩ with ⟨x, h1, h2, h3, h4⟩ | ⟨_, ⟨f', rfl⟩, h1, h2⟩
    · have hx : x ∈ Gd := ⟨h1, h2⟩
      rw [← hqπ x hx] at h4
      exact Or.inl ⟨qp x, hfree ▸ ⟨x, hx, rfl⟩, hnotA' x hx h3, h4⟩
    · exact Or.inr ⟨f', fun h => h1 (congrArg Sum.inr h), h2⟩
  · intro w hw hwA f hf
    rw [hfree] at hw
    obtain ⟨x, hx, rfl⟩ := hw
    have hxA := hnotA x hx hwA
    have hs : (Sum.inl (qp x) : PartSurf 𝔅' a hj ⊕ (NodedSurface.sigma Y).S) = pieceProj e 𝔅' a hj x.pt := hqπ x hx
    have hsD : (Sum.inl (qp x) : PartSurf 𝔅' a hj ⊕ (NodedSurface.sigma Y).S) ∈ 𝔇'.D x := by rw [hs, Z3 x hx.1]; exact mem_image_of_mem _ (hptD x)
    have hsd := (Z10 _ ⟨hrange ▸ mem_range_self (qp x), fun x' hx' _ h1 => absurd (Z2.disj x hx.1 x' (Z5 x' hx').1 _ hsD h1 ▸ hx') hxA⟩).2 f hf
    obtain ⟨x', hx', p, hp, h1, κ, h2⟩ := hsd
    obtain rfl : x' = x := Z2.disj x' hx' x hx.1 _ (by rw [← h1, Z3 x' hx']; exact mem_image_of_mem _ hp) hsD
    obtain rfl : p = x'.pt := hdisc'.inj x' (hAF ▸ mem_univ _) hp (hptD x') ((Z4 x' hx' p hp).symm.trans ((congrArg (𝔇'.h x') (h1.trans hs)).trans (Z4 x' hx' _ (hptD x'))))
    refine ⟨κ, ?_⟩
    have h3 : ∀ᶠ s in 𝓝 (Sum.inl (qp x') : PartSurf 𝔅' a hj ⊕ (NodedSurface.sigma Y).S), s ∈ 𝔇'.D x' ∧ Ω f (Θ₀ s) = κ * 𝔇'.h x' s := by
      rw [hs, ← hπ _ (hdout x' hx' hp), eventually_map]
      filter_upwards [h2, (hopen x').mem_nhds hp] with q b1 b2
      exact ⟨by rw [Z3 x' hx']; exact mem_image_of_mem _ b2, by rw [b1, Z4 x' hx' q b2]⟩
    filter_upwards [(continuous_inl.tendsto (qp x')).eventually h3] with ζ hζ
    exact hζ.2.trans (congrArg (κ * ·) (hWh x' hx ζ hζ.1).symm)
  · intro b y hy x hx
    obtain ⟨x', hx', h1⟩ := hGfree b y hy
    obtain rfl : x' = x := RawEnd.pt_injective hB (h1.symm.trans hx)
    rw [← hqp b y hy x' hx' h1, ← Z14]
    exact ⟨fun h => by_contra fun h2 => hnotA' x' hx' h2 h, fun h => ⟨x', h, rfl⟩⟩
  · intro b y hy x hx q hq hqd
    obtain ⟨x', hx', h1⟩ := hGfree b y hy
    obtain rfl : x' = x := RawEnd.pt_injective hB (h1.symm.trans hx)
    have h2 := (hWdom _).1 hqd
    rw [← pieceProj_apply a hj hinj] at h2
    obtain ⟨p', h3, h4, h5⟩ := Z15 (e b q) (hdout x' hx'.1 hq) h2
    rw [pieceProj_apply a hj hinj] at h5
    exact ⟨p', hdomS ▸ h3, h4, h5⟩

end Main

end SFT
