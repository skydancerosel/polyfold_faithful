import SFT.Building.PubLimGeometric
import SFT.Building.ConvergesInvariants
import SFT.Building.PubBuildingIff
import SFT.Building.FiltrationClosed

/-!
# The compactness theorem in the published form gives `SFTCompactness`

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), Theorem 10.1.  The convergence is `PubLim`, the one of 4.5 and 7.3: diffeomorphisms of the domains off the nodal points,
smooth convergence of the complex structures away from finitely many points, uniform convergence of the maps to `Q`, and convergence of the real components up to shifts of the floors.

* `PubLim.shift`: finitely many terms can be left out.
* **`PubLim.convergesTo`**: a sequence with `PubLim` and bounded area converges in the sense of `Building.ConvergesTo`.
* **`PubCompactness`**: compactness with the published convergence, for connected buildings of a fixed type with bounded area.
* **`sftCompactness_of`**: `PubCompactness` implies `SFTCompactness`, for every weight sequence.

`PubCompactness J` is a definition. For `2 ≤ n` and non-degenerate periodic orbits it holds by `orderedCompactness` (`SFT/Compactness/CompactnessTheorem.lean`) and `pubCompactness_of_ordered` (`SFT/Building/PubFromOrdered.lean`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric MeasureTheory
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General NodalSurface SmallDiskStructure SFT.Orbit SFT.Filler

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {m : ℕ} {H : StableHamiltonian E Q m} {J : H.CompatibleJ}

/-! ## 1. Finitely many terms -/

/-- **Finitely many terms can be left out.** -/
def PubLim.shift {X : NodedSurface} {Zn : ℕ → NodedSurface} {B : BuildingData H X} {Bn : ∀ n, BuildingData H (Zn n)} (P : PubLim B Bn) (K : ℕ) : PubLim (Zn := fun n => Zn (n + K)) B fun n => Bn (n + K) where
  χ := P.χ
  hol := P.hol
  r := P.r
  r_symm := P.r_symm
  angle := P.angle
  φ n := P.φ (n + K)
  gl n := P.gl (n + K)
  Γ n := P.Γ (n + K)
  pt n := P.pt (n + K)
  map := (tendsto_add_atTop_nat K).eventually P.map
  E := P.E
  finite_E := P.finite_E
  disjoint_E := P.disjoint_E
  str q hq hqE ψ hψ := by
    obtain ⟨A, h1, h2⟩ := P.str q hq hqE ψ hψ
    have hK : Tendsto (fun p : ℕ × ℂ => (p.1 + K, p.2)) (atTop ×ˢ 𝓝 0) (atTop ×ˢ 𝓝 0) := ((tendsto_add_atTop_nat K).comp tendsto_fst).prodMk tendsto_snd
    exact ⟨fun n => A (n + K), hK.eventually h1, ⟨hK.eventually h2.smooth, h2.smooth_lim, fun i hi => (h2.tendsto i hi).comp hK⟩⟩
  u_lim f hf ε hε := (tendsto_add_atTop_nat K).eventually (P.u_lim f hf ε hε)
  g := P.g
  g_zero := P.g_zero
  g_succ := P.g_succ
  g_top := (tendsto_add_atTop_nat K).eventually P.g_top
  floor_eq := (tendsto_add_atTop_nat K).eventually P.floor_eq
  s j n := P.s j (n + K)
  a_lim q hq hqp := (P.a_lim q hq hqp).comp (((tendsto_add_atTop_nat K).comp tendsto_fst).prodMk tendsto_snd)

/-! ## 2. The convergence -/

/-- `ConvergesTo` depends on the isomorphism classes only. -/
theorem Building.ConvergesTo.congr {ι : Type} {k : ℕ} {δ : OrbitsStar H → ℝ} {𝒰 : Ultrafilter ι} {α β : ι → Building H k δ} {α₀ : Building H k δ} (h : Building.ConvergesTo 𝒰 α α₀) (e : ∀ n, Nonempty (Building.Iso (α n) (β n))) :
    Building.ConvergesTo 𝒰 β α₀ := by
  obtain ⟨I, hI, X, 𝒟, Z, Φ, B, hB, Bn, hBn, h1, h2, h3⟩ := h
  exact ⟨I, hI, X, 𝒟, Z, Φ, B, hB, Bn, hBn, h1, fun n => ⟨(h2 n).some.trans (e n).some⟩, h3⟩

variable [T2Space Q] [CompactSpace Q]

/-- **The published convergence implies `ConvergesTo`**, for buildings with bounded area, after finitely many terms are left out. -/
theorem PubLim.convergesTo (hm : 2 ≤ m) (δ : WeightSequence J) {X : NodalSurface 0} {Z : ℕ → NodalSurface 0} {B : BuildingData H (NodedSurface.ofNodal X)} {Bn : ∀ n, BuildingData H (NodedSurface.ofNodal (Z n))}
    (P : PubLim (Zn := fun n => NodedSurface.ofNodal (Z n)) B Bn) (hB : B.IsPubBuilding J) (hBn : ∀ n, (Bn n).IsPubBuilding J) {A : ℝ} (hA : ∀ n, (NodedSurface.ofNodal (Z n)).surfaceIntegral (pullOm H.om (Bn n).u) ≤ A) :
    ∃ K : ℕ, ∀ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ atTop →
      Building.ConvergesTo 𝒰 (fun n => (⟨_, Bn (n + K), (hBn (n + K)).isBuilding hm δ⟩ : Building H 3 (δ.δ 0).δ)) ⟨_, B, hB.isBuilding hm δ⟩ := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 (P.map.and (P.floor_eq.and P.g_top))
  refine ⟨K, fun 𝒰 h𝒰 => ?_⟩
  have hF : (P.E ∪ (B.neg ∪ B.mark ∪ B.pos)).Finite := P.finite_E.union ((hB.finite_neg.union hB.finite_mark).union hB.finite_pos)
  obtain ⟨𝒟, l, w⟩ := exists_wideDisks (X := X) P.hol hF (disjoint_union_left.2 ⟨P.disjoint_E, hB.free_nodal⟩)
  have hKn : ∀ n, K ≤ n + K := fun n => Nat.le_add_left K n
  have S : (P.shift K).Setup J 𝒟 (P.E ∪ (B.neg ∪ B.mark ∪ B.pos)) l 𝒰 :=
    { w := w, finite_F := hF, E_sub := subset_union_left, free_sub := subset_union_right, le := h𝒰, map := fun n => (hK _ (hKn n)).1, floor_eq := fun n => (hK _ (hKn n)).2.1, top_eq := fun n => (hK _ (hKn n)).2.2, pub := hB, pub_n := fun n => hBn _ }
  obtain ⟨D⟩ := (P.shift K).exists_deg (𝒰 := 𝒰) w hF subset_union_left h𝒰
  have hδ := (δ.δ 0).pos
  exact ⟨Unit, inferInstance, fun _ => X, fun _ => 𝒟, fun n _ => Z (n + K), fun _ => D.inp.degeneration, B.one, (hB.isBuilding hm δ).pull _ le_rfl hδ, fun n => (Bn (n + K)).one, fun n => ((hBn (n + K)).isBuilding hm δ).pull _ le_rfl hδ,
    ⟨Building.transportIso ⟨_, B, hB.isBuilding hm δ⟩ le_rfl hδ _ (sigmaUnit X)⟩, fun n => ⟨Building.transportIso ⟨_, Bn (n + K), (hBn (n + K)).isBuilding hm δ⟩ le_rfl hδ _ (sigmaUnit (Z (n + K)))⟩,
    ⟨S.geometricLim hm δ D fun n => hA (n + K)⟩, S.angleLim hm δ D fun n => hA (n + K)⟩

/-! ## 3. The compactness theorem -/

omit [T2Space Q] [CompactSpace Q] in
/-- **Compactness with the published convergence**, [BEHWZ], Theorem 10.1: a sequence of connected `J̃`-holomorphic stable buildings with the same arithmetic genus `g`, the same number `μ` of marked points, the same periodic orbits `G⁻`, `G⁺` at the free
punctures, and `∫ u*ω ≤ A`, has a subsequence which converges in the sense of `PubLim` to a connected `J̃`-holomorphic stable building.  The bound of the energy in the text is replaced here by the bound of the area and by fixed periodic orbits, see 5.13 there; the
marked points and the punctures have no order.  This is the statement; for the proof see the beginning of the file. -/
def PubCompactness (J : H.CompatibleJ) : Prop :=
  ∀ (g : ℤ) (μ : ℕ) (Gm Gp : Multiset (OrbitsStar H)) (A : ℝ) (Z : ℕ → NodalSurface 0) (Bn : ∀ n, BuildingData H (NodedSurface.ofNodal (Z n))),
    (∀ n, (Bn n).IsPubBuilding J ∧ (Z n).arithGenus = g ∧ (Bn n).mark.ncard = μ ∧ labels (Bn n).neg (Bn n).orbit = Gm ∧ labels (Bn n).pos (Bn n).orbit = Gp ∧ (NodedSurface.ofNodal (Z n)).surfaceIntegral (pullOm H.om (Bn n).u) ≤ A) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (X : NodalSurface 0) (B : BuildingData H (NodedSurface.ofNodal X)), B.IsPubBuilding J ∧ Nonempty (PubLim (Zn := fun n => NodedSurface.ofNodal (Z (φ n))) B fun n => Bn (φ n))

omit [T2Space Q] [CompactSpace Q] in
/-- A surface with one piece is connected. -/
theorem exists_ofNodal_iso {X : NodedSurface} (h : X.genera.card = 1) : ∃ Z : NodalSurface 0, Nonempty ((NodedSurface.ofNodal Z).Iso X) := by
  rw [Building.genera_card, Nat.card_eq_one_iff_unique] at h
  obtain ⟨h1, ⟨i⟩⟩ := h
  let f : Unit ≃ X.PieceIdx := ⟨fun _ => i, fun _ => (), fun _ => rfl, fun _ => Subsingleton.elim _ _⟩
  exact ⟨X.piece i, ⟨((sigmaUnit (X.piece i)).symm.trans (NodedSurface.sigmaIso f fun _ => NodalSurface.Iso.refl (X.piece i))).trans X.pieceIso⟩⟩

omit [T2Space Q] [CompactSpace Q] in
theorem genera_ofNodal (Z : NodalSurface 0) : (NodedSurface.ofNodal Z).genera = {Z.arithGenus} := by
  rw [NodedSurface.genera_eq (sigmaUnit Z)]; rfl

/-- **Compactness in the published form implies `SFTCompactness`**, with the exponential rate at the punctures, for every weight sequence. -/
theorem sftCompactness_of (hm : 2 ≤ m) (h : PubCompactness J) (δ : WeightSequence J) : SFTCompactness δ := by
  rintro ⟨G, μ, Gm, Gp⟩ A hτ
  have hδ := (δ.δ 0).pos
  refine compactForType_of hm fun α hα => ?_
  choose Z e using fun n => exists_ofNodal_iso (X := (α n).dom) (by rw [show (α n).dom.genera = G from congrArg Prod.fst (hα n).2.1]; exact hτ)
  let β : ℕ → Building H 3 (δ.δ 0).δ := fun n => (α n).transport le_rfl hδ _ (e n).some
  have f : ∀ n, (β n).Iso (α n) := fun n => (α n).transportIso le_rfl hδ _ (e n).some
  obtain ⟨g, rfl⟩ := Multiset.card_eq_one.1 hτ
  have hh : ∀ n, (β n).IsHolomorphic := fun n => (Building.Iso.isHolomorphic_iff (f n)).2 (hα n).1
  have ht : ∀ n, (β n).type = ({g}, μ, Gm, Gp) := fun n => (Building.type_iso (f n) le_rfl hδ (δ.δ 0).lt).symm.trans (hα n).2.1
  have ha : ∀ n, (β n).totalArea ≤ A := fun n => by
    rw [Building.totalArea_eq, ← Building.inv_iso (f n) le_rfl hδ (δ.δ 0).lt, ← Building.totalArea_eq]; exact (hα n).2.2
  have hpub : ∀ n, (β n).data.IsPubBuilding J := fun n => (β n).isBuilding.isPubBuilding hm δ (hh n)
  obtain ⟨φ, hφ, X, B, hB, ⟨P⟩⟩ := h g μ Gm Gp A Z (fun n => (β n).data) fun n =>
    ⟨hpub n, Multiset.singleton_inj.1 ((genera_ofNodal (Z n)).symm.trans (congrArg Prod.fst (ht n))), congrArg (fun t => t.2.1) (ht n), congrArg (fun t => t.2.2.1) (ht n), congrArg (fun t => t.2.2.2) (ht n), ha n⟩
  obtain ⟨K, hK⟩ := P.convergesTo hm δ hB (fun n => hpub (φ n)) (A := A) fun n => ha (φ n)
  refine ⟨fun n => φ (n + K), hφ.comp (strictMono_id.add_const K), ⟨_, B, hB.isBuilding hm δ⟩, fun x hx _ => hB.hol x hx, fun 𝒰 h𝒰 => (hK 𝒰 h𝒰).congr fun n => ⟨f (φ (n + K))⟩⟩

end SFT
