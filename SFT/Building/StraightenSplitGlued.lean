import SFT.Building.StraightenSplitRaw
import SFT.Building.PartGlueSurface
import SFT.Building.RestrictMaps

/-!
# Decomposition of glued surfaces, 10: the surfaces of the pieces as a gluing at their nodal points

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8, 12 and 13; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, 4 and 7.

* `IsEndGluing.mapEnds`: a gluing with other names of the ends.
* **`isEndGluing_multiProj`**: the projection onto the glued surface of a building is a gluing at all nodal pairs, with the coordinates of the discs of the building.
* `RawEnd.map`: the ends of a building `C_b` which lies in `B` by an embedding `e_b`, as ends of `B`.
* **`isEndGluing_pieces`**: the surface `⨆ Y_c` is glued at the nodal points of the pieces `C_b`; the result is the disjoint union of the glued surfaces of the pieces and of the complement of the images of the `e_b`.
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

/-! ## 1. Other names of the ends -/

theorem IsEndGluing.mapEnds {S T E E' : Type} {r : ℝ} {U : Set S} {𝔇' : EndDiscs S E'} {𝔓' : EndPairs E'} {𝔇 : EndDiscs S E} {𝔓 : EndPairs E} {Θ : S → T} {R : Set T} (H : IsEndGluing r U 𝔇' 𝔓' Θ R)
    {ν : E' → E} (hν : InjOn ν 𝔓'.A) (hA : 𝔓.A = ν '' 𝔓'.A) (hσ : ∀ e ∈ 𝔓'.A, 𝔓.σ (ν e) = ν (𝔓'.σ e)) (hc : ∀ e ∈ 𝔓'.A, 𝔓.c (ν e) = 𝔓'.c e) (hD : ∀ e ∈ 𝔓'.A, 𝔇.D (ν e) = 𝔇'.D e)
    (hh : ∀ e ∈ 𝔓'.A, ∀ p ∈ 𝔇'.D e, 𝔇.h (ν e) p = 𝔇'.h e p) : IsEndGluing r U 𝔇 𝔓 Θ R := by
  have hdom : 𝔓.dom 𝔇 r U = 𝔓'.dom 𝔇' r U := by
    ext p
    refine and_congr Iff.rfl ⟨fun h e he h0 hp => ?_, fun h => ?_⟩
    · have := h (ν e) (hA ▸ mem_image_of_mem ν he) (by rwa [hc e he]) (by rwa [hD e he])
      rwa [hc e he, hh e he p hp] at this
    · rw [hA]
      rintro _ ⟨e, he, rfl⟩ h0 hp
      rw [hc e he] at h0 ⊢
      rw [hD e he] at hp
      rw [hh e he p hp]
      exact h e he h0 hp
  have hrel : ∀ p q, (∃ e ∈ 𝔓.A, 𝔓.Rel 𝔇 r e p q) ↔ ∃ e ∈ 𝔓'.A, 𝔓'.Rel 𝔇' r e p q := fun p q => by
    have key : ∀ e ∈ 𝔓'.A, (𝔓.Rel 𝔇 r (ν e) p q ↔ 𝔓'.Rel 𝔇' r e p q) := fun e he => by
      have hs := H.pairs.mem e he
      rw [EndPairs.Rel, EndPairs.Rel, hc e he, hσ e he, hD e he, hD _ hs]
      constructor
      · rintro ⟨h1, ⟨h2, h3⟩, ⟨h4, h5⟩, h6⟩
        rw [hh e he p h2] at h3 h6; rw [hh _ hs q h4] at h5 h6
        exact ⟨h1, ⟨h2, h3⟩, ⟨h4, h5⟩, h6⟩
      · rintro ⟨h1, ⟨h2, h3⟩, ⟨h4, h5⟩, h6⟩
        rw [← hh e he p h2] at h3 h6; rw [← hh _ hs q h4] at h5 h6
        exact ⟨h1, ⟨h2, h3⟩, ⟨h4, h5⟩, h6⟩
    rw [hA]
    exact ⟨fun ⟨_, ⟨e, he, rfl⟩, h⟩ => ⟨e, he, (key e he).1 h⟩, fun ⟨e, he, h⟩ => ⟨_, ⟨e, he, rfl⟩, (key e he).2 h⟩⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, fun t => by rw [hdom]; exact H.onto t, fun p hp q hq => by rw [hrel]; exact H.eq_iff p (hdom ▸ hp) q (hdom ▸ hq)⟩ <;> rw [hA]
  · rintro _ ⟨e, he, rfl⟩; rw [hD e he]; exact H.discs.sub e he
  · rintro _ ⟨e, he, rfl⟩ p hp; rw [hD e he] at hp; rw [hh e he p hp]; exact H.discs.lt e he p hp
  · rintro _ ⟨e, he, rfl⟩ z hz
    obtain ⟨p, hp, h⟩ := H.discs.onto e he z hz
    exact ⟨p, by rw [hD e he]; exact hp, by rw [hh e he p hp]; exact h⟩
  · rintro _ ⟨e, he, rfl⟩ p hp q hq h
    rw [hD e he] at hp hq
    rw [hh e he p hp, hh e he q hq] at h
    exact H.discs.inj e he hp hq h
  · rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ p hp hq
    rw [hD e he] at hp; rw [hD e' he'] at hq
    rw [H.discs.disj e he e' he' p hp hq]
  · rintro _ ⟨e, he, rfl⟩; rw [hσ e he]; exact mem_image_of_mem ν (H.pairs.mem e he)
  · rintro _ ⟨e, he, rfl⟩; rw [hσ e he, hσ _ (H.pairs.mem e he), H.pairs.invol e he]
  · rintro _ ⟨e, he, rfl⟩ h; rw [hσ e he] at h; exact H.pairs.ne e he (hν (H.pairs.mem e he) he h)
  · rintro _ ⟨e, he, rfl⟩; rw [hσ e he, hc _ (H.pairs.mem e he), hc e he, H.pairs.c_σ e he]
  · rintro _ ⟨e, he, rfl⟩; rw [hc e he]; exact H.pairs.c_lt e he

section Main

variable {E₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E₀ Q] [IsManifold 𝓘(ℝ, E₀) ∞ Q] {n : ℕ} {H : StableHamiltonian E₀ Q n}

/-! ## 2. The glued surface -/

section Proj

variable {I : Type} [Finite I] {Y : I → NodalSurface 0} {C : BuildingData H (NodedSurface.sigma Y)} {k : ℕ} {δ₀ : OrbitsStar H → ℝ}

theorem symm_rawEnd (hC : C.IsBuilding k δ₀) (𝔅 : BuildingDisks C) {c : I} (x : nodalPts (Y c)) (w : ℂ) : (𝔅.chart ⟨c, x.1⟩).symm w = (⟨c, (𝔅.𝒟 c).pt x w⟩ : (NodedSurface.sigma Y).S) := by
  rw [chart_nodal' x fun h => Set.disjoint_left.1 hC.free_nodal (h.elim (fun h => Or.inl (Or.inl h)) Or.inr) (mem_nodalPts_sigma.2 x.2)]
  exact sigmaChart_symm c _ w

/-- **The projection onto the glued surface is a gluing at all nodal pairs.** -/
theorem isEndGluing_multiProj (hC : C.IsBuilding k δ₀) (𝔅 : BuildingDisks C) (a : MultiPar Y) {j : ∀ c, AlmostComplexStructure E2 (Y c).S} (hj : ∀ c, (𝔅.𝒟 c).AgreesOn (j c)) :
    IsEndGluing 1 univ (discsAt 𝔅 RawEnd.pt fun _ z => z) (rawPairs C fun c => (a c).1) (MultiDisks.proj 𝔅.𝒟 a hj) univ := by
  have hd := isDiscs_discsAt (𝔅 := 𝔅) (g := fun _ z => z) (RawEnd.pt_mem (B := C)) (RawEnd.pt_injective hC) fun _ => isDiscMap_id
  have hm : ∀ {c : I} {x : nodalPts (Y c)} {p}, p ∈ (discsAt 𝔅 RawEnd.pt fun _ z => z).D (.inl ⟨c, x⟩) ↔ ∃ w : ℂ, ‖w‖ < 1 ∧ (⟨c, (𝔅.𝒟 c).pt x w⟩ : (NodedSurface.sigma Y).S) = p := fun {c x p} => by
    refine (mem_discsAt_iff RawEnd.pt_mem).trans (exists_congr fun w => and_congr Iff.rfl ?_)
    exact (symm_rawEnd hC 𝔅 x w) ▸ Iff.rfl
  have hh : ∀ {c : I} {x : nodalPts (Y c)} {w : ℂ}, ‖w‖ ≤ 1 → (discsAt 𝔅 RawEnd.pt fun _ z => z).h (.inl ⟨c, x⟩) ⟨c, (𝔅.𝒟 c).pt x w⟩ = w := fun {c x w} hw =>
    (congrArg ((discsAt 𝔅 RawEnd.pt fun _ z => z).h (.inl ⟨c, x⟩)) (symm_rawEnd hC 𝔅 x w)).symm.trans (discsAt_h (e := (.inl ⟨c, x⟩ : RawEnd C)) RawEnd.pt_mem hw)
  have hdom : ∀ p, p ∈ (rawPairs C fun c => (a c).1).dom (discsAt 𝔅 RawEnd.pt fun _ z => z) 1 univ ↔ p ∈ MultiDisks.dom 𝔅.𝒟 a := fun p => by
    rw [MultiDisks.mem_dom_iff_pt]
    constructor
    · rintro h c x w h0 hw rfl
      have hw1 := hw.trans_lt ((a c).norm_lt x)
      have h2 := h.2 (.inl ⟨c, x⟩) ⟨_, rfl⟩ h0 (hm.2 ⟨w, hw1, rfl⟩)
      rw [hh hw1.le, one_mul] at h2
      exact absurd hw (not_le.2 h2)
    · refine fun h => ⟨mem_univ _, ?_⟩
      rintro _ ⟨⟨c, x⟩, rfl⟩ h0 hp
      obtain ⟨w, hw, rfl⟩ := hm.1 hp
      rw [hh hw.le, one_mul]
      exact not_le.1 fun h1 => h c x w h0 h1 rfl
  refine ⟨hd.mono (subset_univ _), isPairing_raw fun i e => by rw [one_pow]; exact (a i).2 e, fun t => ⟨fun _ => ?_, fun _ => mem_univ _⟩, fun p hp q hq => ?_⟩
  · obtain ⟨p, hp, h⟩ := MultiDisks.exists_rep hj t
    exact ⟨p, (hdom p).2 hp, h⟩
  · refine (MultiDisks.proj_eq_iff hj ((hdom p).1 hp) ((hdom q).1 hq)).trans (or_congr Iff.rfl ?_)
    rw [MultiDisks.rel_iff_pt]
    constructor
    · rintro ⟨c, x, w, w', h0, h1, h2, h3, rfl, rfl⟩
      refine ⟨.inl ⟨c, x⟩, ⟨_, rfl⟩, h0, ⟨hm.2 ⟨w, h1, rfl⟩, ?_⟩, ⟨hm.2 ⟨w', h2, rfl⟩, ?_⟩, ?_⟩
      · rw [hh h1.le]; exact h1
      · exact (congrArg norm (hh (x := partner x) h2.le)).trans_lt h2
      · exact (congrArg₂ (· * ·) (hh h1.le) (hh (x := partner x) h2.le)).trans h3
    · rintro ⟨_, ⟨⟨c, x⟩, rfl⟩, h0, ⟨h1, -⟩, ⟨h2, -⟩, h3⟩
      obtain ⟨w, h4, rfl⟩ := hm.1 h1
      obtain ⟨w', h5, rfl⟩ := hm.1 h2
      exact ⟨c, x, w, w', h0, h4, h5, (congrArg₂ (· * ·) (hh h4.le) (hh (x := partner x) h5.le)).symm.trans h3, rfl, rfl⟩

end Proj

/-! ## 3. The ends of the pieces -/

section Pieces

variable {I I' : Type} [Finite I] [Finite I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {C : BuildingData H (NodedSurface.sigma Y')}
  {e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S} {k k' : ℕ} {δ₀ δ₁ : OrbitsStar H → ℝ}

theorem RawEnd.exists_pt {p : (NodedSurface.sigma Y).S} (hp : p ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts) : ∃ x : RawEnd B, x.pt = p := by
  rcases free_or_nodal hp with h | h
  · exact ⟨.inr ⟨p, h⟩, rfl⟩
  · exact ⟨.inl ⟨p.1, p.2, h⟩, rfl⟩

theorem IsRestr_mem (hC : C.IsBuilding k' δ₁) (hR : C.IsRestr B e) (hI : IsEmpty (IfacePair C)) {p : (NodedSurface.sigma Y').S} (hp : p ∈ C.punct ∪ (NodedSurface.sigma Y').nodalPts) : e p ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts := by
  rcases hp with h | h
  · exact Or.inl ((hR.punct p).2 h)
  · obtain ⟨c, x, h⟩ : ∃ c, ∃ x : nodalPts (Y' c), p = ⟨c, x.1⟩ := ⟨p.1, ⟨p.2, mem_nodalPts_sigma.1 h⟩, rfl⟩
    have h1 : s(p, (⟨c, (partner x).1⟩ : (NodedSurface.sigma Y').S)) ∈ (NodedSurface.sigma Y').nodes := h ▸ mem_nodes_sigma.2 ⟨c, x, rfl, rfl⟩
    rcases hC.floor_node _ _ h1 with h2 | h2 | h2
    · exact Or.inr ⟨_, (hR.node _ _ ⟨h1, h2⟩).1, Sym2.mem_mk_left _ _⟩
    · exact (hI.false ⟨(_, _), h2⟩).elim
    · exact (hI.false ⟨(_, _), h2⟩).elim

variable (hC : C.IsBuilding k' δ₁) (hR : C.IsRestr B e) (hI : IsEmpty (IfacePair C))

/-- **The ends of `C` as ends of `B`.** -/
def RawEnd.map (x : RawEnd C) : RawEnd B := (RawEnd.exists_pt (IsRestr_mem hC hR hI x.pt_mem)).choose

theorem RawEnd.pt_map (x : RawEnd C) : (x.map hC hR hI).pt = e x.pt := (RawEnd.exists_pt (IsRestr_mem hC hR hI x.pt_mem)).choose_spec

theorem RawEnd.map_injective : Injective (RawEnd.map hC hR hI) := fun x y h =>
  RawEnd.pt_injective hC (hR.emb.injective ((x.pt_map hC hR hI).symm.trans ((congrArg RawEnd.pt h).trans (y.pt_map hC hR hI))))

/-- At the nodal points: the image and the partner. -/
theorem RawEnd.map_inl (hB : B.IsBuilding k δ₀) {c' : I'} (x' : nodalPts (Y' c')) : ∃ c, ∃ x : nodalPts (Y c), e ⟨c', x'.1⟩ = ⟨c, x.1⟩ ∧ RawEnd.map hC hR hI (.inl ⟨c', x'⟩) = .inl ⟨c, x⟩ ∧
    RawEnd.map hC hR hI (.inl ⟨c', partner x'⟩) = .inl ⟨c, partner x⟩ ∧ s((⟨c', x'.1⟩ : (NodedSurface.sigma Y').S), ⟨c', (partner x').1⟩) ∈ (NodedSurface.sigma Y').nodes ∧
    (∀ y ∈ s((⟨c', x'.1⟩ : (NodedSurface.sigma Y').S), ⟨c', (partner x').1⟩), y ∉ C.punct) := by
  have h1 : s((⟨c', x'.1⟩ : (NodedSurface.sigma Y').S), (⟨c', (partner x').1⟩ : (NodedSurface.sigma Y').S)) ∈ (NodedSurface.sigma Y').nodes := mem_nodes_sigma.2 ⟨c', x', rfl, rfl⟩
  have h2 : C.IsNode (⟨c', x'.1⟩ : (NodedSurface.sigma Y').S) ⟨c', (partner x').1⟩ := by
    rcases hC.floor_node _ _ h1 with h2 | h2 | h2
    · exact ⟨h1, h2⟩
    · exact (hI.false ⟨(_, _), h2⟩).elim
    · exact (hI.false ⟨(_, _), h2⟩).elim
  obtain ⟨c, x, h3, h4⟩ := mem_nodes_sigma.1 (hR.node _ _ h2).1
  refine ⟨c, x, h3, RawEnd.pt_injective hB ((RawEnd.pt_map hC hR hI _).trans h3), RawEnd.pt_injective hB ((RawEnd.pt_map hC hR hI _).trans h4), h1, fun y hy hp => ?_⟩
  have hyn : y ∈ (NodedSurface.sigma Y').nodalPts := ⟨_, h1, hy⟩
  rcases hp with (hp | ⟨z, hp⟩) | (hp | ⟨z, hp⟩)
  · exact Set.disjoint_left.1 hC.free_nodal (Or.inr hp) hyn
  · exact hI.false ⟨(_, _), hp⟩
  · exact Set.disjoint_left.1 hC.free_nodal (Or.inl (Or.inl hp)) hyn
  · exact hI.false ⟨(_, _), hp⟩

end Pieces

/-! ## 4. The pieces -/

section Union

variable {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {k : ℕ} {δ₀ : OrbitsStar H → ℝ} {𝔅 : BuildingDisks B}
  {K : Type} {I' : K → Type} [∀ b, Finite (I' b)] {Y' : ∀ b, I' b → NodalSurface 0} {C : ∀ b, BuildingData H (NodedSurface.sigma (Y' b))} {k' : K → ℕ} {δ₁ : K → OrbitsStar H → ℝ}
  {e : ∀ b, (NodedSurface.sigma (Y' b)).S → (NodedSurface.sigma Y).S} (hC : ∀ b, (C b).IsBuilding (k' b) (δ₁ b)) (hR : ∀ b, (C b).IsRestr B (e b)) (hI : ∀ b, IsEmpty (IfacePair (C b)))
  (𝔅' : ∀ b, BuildingDisks (C b)) (a : ∀ b, MultiPar (Y' b)) {j : ∀ b c, AlmostComplexStructure E2 (Y' b c).S} (hj : ∀ b c, ((𝔅' b).𝒟 c).AgreesOn (j b c))

/-- **The inner ends**: the nodal points of the pieces. -/
def innerEnds : Set (RawEnd B) := {x | ∃ b, ∃ x' : Σ c, nodalPts (Y' b c), RawEnd.map (hC b) (hR b) (hI b) (.inl x') = x}

open Classical in
variable (e) in
/-- **The projection onto the glued surfaces of the pieces**; the identity on the complement of the pieces. -/
def pieceProj (y : (NodedSurface.sigma Y).S) : (Σ b, (MultiDisks.glued (𝔅' b).𝒟 (a b) (hj b)).S) ⊕ (NodedSurface.sigma Y).S :=
  if h : ∃ x : Σ b, (NodedSurface.sigma (Y' b)).S, e x.1 x.2 = y then .inl ⟨h.choose.1, MultiDisks.proj (𝔅' h.choose.1).𝒟 (a h.choose.1) (hj h.choose.1) h.choose.2⟩ else .inr y

variable {𝔅'} (hinj : Injective fun x : Σ b, (NodedSurface.sigma (Y' b)).S => e x.1 x.2)

include hinj in
theorem pieceProj_apply (b : K) (y : (NodedSurface.sigma (Y' b)).S) : pieceProj e 𝔅' a hj (e b y) = .inl ⟨b, MultiDisks.proj (𝔅' b).𝒟 (a b) (hj b) y⟩ := by
  have h : ∃ x : Σ b, (NodedSurface.sigma (Y' b)).S, e x.1 x.2 = e b y := ⟨⟨b, y⟩, rfl⟩
  have h1 : h.choose = ⟨b, y⟩ := hinj h.choose_spec
  have h2 : ∀ x : Σ b, (NodedSurface.sigma (Y' b)).S, x = ⟨b, y⟩ → (Sum.inl ⟨x.1, MultiDisks.proj (𝔅' x.1).𝒟 (a x.1) (hj x.1) x.2⟩ : (Σ b, (MultiDisks.glued (𝔅' b).𝒟 (a b) (hj b)).S) ⊕ (NodedSurface.sigma Y).S) = .inl ⟨b, MultiDisks.proj (𝔅' b).𝒟 (a b) (hj b) y⟩ := by
    rintro _ rfl; rfl
  exact (dif_pos h).trans (h2 _ h1)

theorem pieceProj_of_notMem {y : (NodedSurface.sigma Y).S} (h : ∀ b, y ∉ range (e b)) : pieceProj e 𝔅' a hj y = .inr y := dif_neg fun ⟨x, hx⟩ => h x.1 ⟨x.2, hx⟩

/-- **The surface of `B` is glued at the nodal points of the pieces**: the discs of the pieces are those of `B`, the coordinates at the inner ends are those of `B`, and the constants are those of the pieces. -/
theorem isEndGluing_pieces (hB : B.IsBuilding k δ₀) (hD : ∀ b, DiscRestr (𝔅' b) 𝔅 (e b)) (hinj : Injective fun x : Σ b, (NodedSurface.sigma (Y' b)).S => e x.1 x.2) {g : RawEnd B → ℂ → ℂ} {c : ∀ c, (Y c).nodes → ℂ}
    (hg : ∀ x ∈ innerEnds hC hR hI, ∀ z, ‖z‖ < 1 → g x z = z) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hc : ∀ i e, ‖c i e‖ < r ^ 2)
    (hca : ∀ b c' (x' : nodalPts (Y' b c')) i (x : nodalPts (Y i)), e b ⟨c', x'.1⟩ = ⟨i, x.1⟩ → c i (nodeOf x) = (a b c').at' x') :
    IsEndGluing r univ (discsAt 𝔅 RawEnd.pt g) ((rawPairs B c).only (innerEnds hC hR hI)) (pieceProj e 𝔅' a hj) (range Sum.inl ∪ Sum.inr '' {y | ∀ b, y ∉ range (e b)}) := by
  have hDi : ∀ b (x : RawEnd (C b)) y, e b y ∈ (discsAt 𝔅 RawEnd.pt g).D (x.map (hC b) (hR b) (hI b)) ↔ y ∈ (discsAt (𝔅' b) RawEnd.pt fun _ z => z).D x := fun b x y => by
    rw [mem_discsAt_iff RawEnd.pt_mem, mem_discsAt_iff RawEnd.pt_mem, RawEnd.pt_map]
    refine exists_congr fun z => and_congr_right fun hz => ?_
    rw [← hD b x.pt x.pt_mem z (mem_closedBall_zero_iff.2 hz.le)]
    exact (hR b).emb.injective.eq_iff
  have hDs : ∀ b (x : RawEnd (C b)), (discsAt 𝔅 RawEnd.pt g).D (x.map (hC b) (hR b) (hI b)) ⊆ range (e b) := fun b x y hy => by
    rw [mem_discsAt_iff RawEnd.pt_mem, RawEnd.pt_map] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    rw [← hD b x.pt x.pt_mem z (mem_closedBall_zero_iff.2 hz.le)]
    exact mem_range_self _
  have hcon : ∀ b (x' : Σ c, nodalPts (Y' b c)), (rawPairs B c).c (RawEnd.map (hC b) (hR b) (hI b) (.inl x')) = (rawPairs (C b) fun i => (a b i).1).c (.inl x') := fun b x' => by
    obtain ⟨i, x, h1, h2, -⟩ := RawEnd.map_inl (hC b) (hR b) (hI b) hB x'.2
    rw [h2]; exact hca b x'.1 x'.2 i x h1
  have key : ∀ b, IsEndGluing r univ ((discsAt 𝔅 RawEnd.pt g).pull (e b)) ((rawPairs B c).only (range fun x' : Σ c, nodalPts (Y' b c) => RawEnd.map (hC b) (hR b) (hI b) (.inl x'))) (MultiDisks.proj (𝔅' b).𝒟 (a b) (hj b)) univ := fun b => by
    have h1 := (isEndGluing_multiProj (hC b) (𝔅' b) (a b) (hj b)).shrink le_rfl hr hr1 (by
      rintro _ ⟨x', rfl⟩
      rw [← hcon b x']
      obtain ⟨i, x, -, h2, -⟩ := RawEnd.map_inl (hC b) (hR b) (hI b) hB x'.2
      rw [h2]; exact hc _ _)
    refine h1.mapEnds (ν := RawEnd.map (hC b) (hR b) (hI b)) (RawEnd.map_injective _ _ _).injOn ?_ ?_ ?_ ?_ ?_
    · exact range_comp (RawEnd.map (hC b) (hR b) (hI b)) Sum.inl
    · rintro _ ⟨x', rfl⟩
      obtain ⟨i, x, -, h2, h3, -⟩ := RawEnd.map_inl (hC b) (hR b) (hI b) hB x'.2
      exact (congrArg (rawPairs B c).σ h2).trans h3.symm
    · rintro _ ⟨x', rfl⟩; exact hcon b x'
    · rintro x -; ext y; exact hDi b x y
    · rintro _ ⟨x', rfl⟩ y hy
      obtain ⟨z, hz, rfl⟩ := (mem_discsAt_iff RawEnd.pt_mem).1 hy
      rw [discsAt_h RawEnd.pt_mem hz.le]
      have h3 : e b (((𝔅' b).chart (RawEnd.pt (.inl x' : RawEnd (C b)))).symm z) = (𝔅.chart (RawEnd.pt (RawEnd.map (hC b) (hR b) (hI b) (.inl x')))).symm z := by
        rw [RawEnd.pt_map]; exact hD b (RawEnd.pt (.inl x' : RawEnd (C b))) (RawEnd.pt_mem _) z (mem_closedBall_zero_iff.2 hz.le)
      refine (congrArg _ h3).trans ((discsAt_h RawEnd.pt_mem hz.le).trans (hg _ ⟨b, x', rfl⟩ z hz))
  have hu := IsEndGluing.union (𝔇 := discsAt 𝔅 RawEnd.pt g) (𝔓 := (rawPairs B c).only (innerEnds hC hR hI)) e hinj (Aj := fun b => range fun x' : Σ c, nodalPts (Y' b c) => RawEnd.map (hC b) (hR b) (hI b) (.inl x'))
    (fun x => Iff.rfl) (fun b => by rintro _ ⟨x', rfl⟩; exact hDs b (.inl x')) key (T := (Σ b, (MultiDisks.glued (𝔅' b).𝒟 (a b) (hj b)).S) ⊕ (NodedSurface.sigma Y).S) (fun b t => .inl ⟨b, t⟩) (fun x y h => Sum.inl_injective h)
    (Θ := pieceProj e 𝔅' a hj) (pieceProj_apply a hj hinj) (fun p hp q hq h => ?_) (fun p hp b t h => ?_)
  · refine cast (congrArg (IsEndGluing r univ _ _ _) (congrArg₂ (· ∪ ·) rfl (image_congr fun y hy => pieceProj_of_notMem a hj hy))) hu
  · rw [pieceProj_of_notMem a hj hp, pieceProj_of_notMem a hj hq] at h; exact Sum.inr_injective h
  · rw [pieceProj_of_notMem a hj hp] at h; cases h

end Union

end Main

end SFT
