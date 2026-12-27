import SFT.Building.InterleaveTarget
import SFT.Building.InterleavePlaced
import SFT.Building.InterleaveScales
import SFT.Building.InterleaveReshift
import SFT.Building.InterleaveLevels
import SFT.Building.Fullness
import SFT.Building.BuildingConvergeParams
import SFT.Building.SplitFamily
import SFT.Perturbation.PieceLimitsDropPar

/-!
# Interleaving: the limit, one family, and the pieces in the coordinates of its restrictions

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4, 11.2, 12.3; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory* (arXiv math/0308183), Chapters 8 and 9.

* `ChartConv.nonempty_of_ultrafilter`: convergence in the space of buildings along an ultrafilter, in the coordinates of a full chart at the limit.
* `FamConv.IsLev.reshift`: the levels after a change of the parameters `r`.
* `InterleaveData`: finitely many sequences `z_c` of buildings of one floor which converge to `y_c`; a building `B` which consists of the `y_c` and of columns; a natural family of `B` and its restrictions to the parts; one sequence `r_i → 0` of parameters of the interfaces of `B`; and the convergence of the `z_c` in the coordinates of the
restrictions, where the parameter of an interface of `y_c` is that of the chain of interfaces of `B`, and the level of a floor of `y_c` is the level of the floor of `B` in which it lies.
* **`exists_interleaveData`**: such data exist.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open _root_.Polyfold _root_.Polyfold.CylinderSobolev _root_.Polyfold.GroupoidalCategory
open GWMemoir GWMemoir.General GWMemoir.Neck SFT.Orbit SFT.Filler MarkedSurface

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. Convergence along an ultrafilter -/

/-- A diagonal sequence along an ultrafilter. -/
theorem exists_seq_of_forall_eventually_ultrafilter {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {P : ℕ → ℕ → Prop} (h : ∀ k, ∀ᶠ i in (𝒰 : Filter ℕ), P k i) :
    ∃ φ : ℕ → ℕ, Tendsto φ 𝒰 atTop ∧ ∀ᶠ i in (𝒰 : Filter ℕ), P (φ i) i := by
  classical
  let φ : ℕ → ℕ := fun i => Nat.findGreatest (fun k => P k i) i
  refine ⟨φ, tendsto_atTop.2 fun k => ?_, ?_⟩
  · filter_upwards [h k, h𝒰 (eventually_ge_atTop k)] with i h1 h2 using Nat.le_findGreatest h2 h1
  · filter_upwards [h 0] with i h1
    exact Nat.findGreatest_spec (P := fun k => P k i) (Nat.zero_le i) h1

/-- **Convergence in the space of buildings along an ultrafilter**, in the coordinates of a full chart at the limit. -/
theorem ChartConv.nonempty_of_ultrafilter [CompactSpace Q] {X : ChartData δ} (hX : X.IsFull) {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {αs : ℕ → Building H 3 (δ.δ 0).δ}
    (h : Tendsto (fun i => buildingClass δ (αs i)) 𝒰 (@nhds _ (orbitTop (buildingsData δ).compatible (buildingsData δ).cover) (buildingClass δ (bld X.hB)))) : Nonempty (ChartConv X (𝒰 : Filter ℕ) αs) := by
  let _inst := orbitTop (buildingsData δ).compatible (buildingsData δ).cover
  obtain ⟨Φc, -⟩ := X.exists_isoCenter
  let Ψ : (buildingUniformizers δ fun _ => True).Unif := ⟨X.uniformizer hX, _, ChartData.uniformizer_isAt hX X.centerPt, X, hX, trivial, rfl⟩
  have h1 : ∀ k : ℕ, ∀ᶠ i in (𝒰 : Filter ℕ), ∃ q : X.Space, q.down.1 ∈ ball X.center (1 / ((k : ℝ) + 1)) ∧ Nonempty (Building.Iso (ChartData.glued q.down.1 q.down.2) (αs i)) := fun k => by
    have h2 : IsOpen {q : X.Space | q.down.1 ∈ ball X.center (1 / ((k : ℝ) + 1))} := isOpen_ball.preimage (continuous_subtype_val.comp Homeomorph.ulift.continuous)
    have h3 := isOpen_image_orbitTop (buildingsData δ).compatible (buildingsData δ).cover Ψ h2
    have h4 : buildingClass δ (bld X.hB) ∈ (fun q => (buildings δ).π (Ψ.1.obj q)) '' {q : X.Space | q.down.1 ∈ ball X.center (1 / ((k : ℝ) + 1))} :=
      ⟨X.centerPt, mem_ball_self (by positivity), ((buildingClass_eq_iff _).2 ⟨Φc⟩).symm⟩
    filter_upwards [h.eventually (h3.mem_nhds h4)] with i ⟨q, hq, hq'⟩
    obtain ⟨Θ⟩ := (buildingClass_eq_iff _).1 hq'.symm
    exact ⟨q, hq, ⟨Θ.symm⟩⟩
  obtain ⟨φ, hφ, hφ'⟩ := exists_seq_of_forall_eventually_ultrafilter h𝒰 h1
  classical
  let q : ℕ → X.Space := fun i => if h : ∃ q : X.Space, q.down.1 ∈ ball X.center (1 / ((φ i : ℝ) + 1)) ∧ Nonempty (Building.Iso (ChartData.glued q.down.1 q.down.2) (αs i)) then h.choose else X.centerPt
  have h5 : ∀ᶠ i in (𝒰 : Filter ℕ), (q i).down.1 ∈ ball X.center (1 / ((φ i : ℝ) + 1)) ∧ Nonempty (Building.Iso (ChartData.glued (q i).down.1 (q i).down.2) (αs i)) := by
    filter_upwards [hφ'] with i hi
    have e : q i = hi.choose := dif_pos hi
    rw [e]; exact hi.choose_spec
  refine ChartConv.nonempty_of_params X (p := fun i => (q i).down.1) ?_ (fun i => (q i).down.2) (h5.mono fun _ h => h.2)
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) (h5.mono fun i hi => (mem_ball.1 hi.1).le) ?_)
  exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ

/-! ## 2. The levels -/

namespace FamConv

variable {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {P₀ F₀ : Set (NodedSurface.sigma Y).S} {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ}
  {𝓕 : BuildingFamily B P₀ F₀} {L : BaseLoops B N} {β : ℝ → ℝ} {v₀ : (ZSp δ hB N) 0} {ι : Type} {l : Filter ι} {αs : ι → Building H 3 (δ.δ 0).δ}

/-- If the limit of buildings of one floor has several floors, all interfaces are glued. -/
theorem eventually_ne_zero (C : FamConv 𝓕 L β v₀ l αs) (h : ∀ᶠ i in l, (αs i).data.top = 0) : ∀ᶠ i in l, ∀ m, C.r i m ≠ 0 := by
  filter_upwards [C.iso, h] with i ⟨hb, ⟨Θ⟩⟩ h1 m hm
  have h2 : (𝓕.gluedData (C.pp i) (C.a' i) (C.u' i)).top = 0 := Θ.top.symm.trans h1
  have h3 : (Finset.univ.filter fun m => C.r i m = 0).card = 0 := (floorIndex_last (r := C.r i)).symm.trans h2
  exact Finset.notMem_empty m (Finset.card_eq_zero.1 h3 ▸ Finset.mem_filter.2 ⟨Finset.mem_univ m, hm⟩)

/-- **The levels after a change of the parameters.** -/
theorem IsLev.reshift {C C₂ : FamConv 𝓕 L β v₀ l αs} {i : ι} {σ e : Fin (B.top + 1) → ℝ} (h : C.IsLev i σ) (hrd : ∀ y, C₂.rd i y = tShift (e (flo hB y)) (C.rd i y))
    (hgs : ∀ j, gluedShift (C.r i) j - gluedShift (C₂.r i) j = e j - e 0)
    (hiso : ∀ hb₀ : (𝓕.gluedData (C.pp i) (C.a' i) (C.u' i)).IsBuilding 3 (δ.δ 0).δ, ∃ (hb : (𝓕.gluedData (C₂.pp i) (C₂.a' i) (C₂.u' i)).IsBuilding 3 (δ.δ 0).δ) (Θ : Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) ⟨_, _, hb₀⟩),
      ∀ y, Θ.φ.φ (𝓕.prP (C₂.pp i) y) = 𝓕.prP (C.pp i) y) : C₂.IsLev i fun j => σ j - e j := by
  obtain ⟨hb, Θ₀, s, a1, a2⟩ := h
  obtain ⟨hb₂, Θ, hΘ⟩ := hiso hb
  refine ⟨hb₂, Θ.trans Θ₀, s - e 0, fun ζ hζ => ?_, fun j => ?_⟩
  · have h1 : Θ.φ.φ ζ ∉ (𝓕.gluedData (C.pp i) (C.a' i) (C.u' i)).punct := fun h => hζ (by
      have h2 := Θ.rel.punct
      rw [punct_pull] at h2
      exact h2 ▸ (show ζ ∈ Θ.φ.φ ⁻¹' _ from h))
    obtain ⟨y, -, rfl⟩ : ∃ y, y ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar (C₂.pp i).1) ∧ 𝓕.prP (C₂.pp i) y = ζ := MultiDisks.exists_rep _ ζ
    refine (a1 _ h1).trans ?_
    rw [hΘ y]
    have h3 := congrArg Prod.fst (hrd y)
    have h4 : C₂.a' i (𝓕.prP (C₂.pp i) y) - gluedShift (C₂.r i) (flo hB y) = C.a' i (𝓕.prP (C.pp i) y) - gluedShift (C.r i) (flo hB y) + e (flo hB y) := h3
    linarith [hgs (flo hB y)]
  · change σ j - e j = _
    rw [a2]; linarith [hgs j]

end FamConv

/-! ## 3. The data -/

variable {K S : Type}

/-- **The limit of finitely many sequences of buildings of one floor, in one family.** -/
structure InterleaveData (𝒰 : Ultrafilter ℕ) (z : K → ℕ → Building H 3 (δ.δ 0).δ) (col : S → orbits H) {β : ℝ → ℝ} (hβ : IsCutoff β) where
  /-- the domain of the building `B` -/
  I : Type
  fI : Fintype I
  Y : I → NodalSurface 0
  B : BuildingData H (NodedSurface.sigma Y)
  hB : B.IsBuilding 3 (δ.δ 0).δ
  /-- the domains of its parts -/
  I' : K → Type
  fI' : ∀ c, Fintype (I' c)
  Y' : ∀ c, I' c → NodalSurface 0
  C : ∀ c, BuildingData H (NodedSurface.sigma (Y' c))
  hC : ∀ c, (C c).IsBuilding 3 (δ.δ 0).δ
  /-- the floors of `B` in which the floors of the parts lie -/
  f : K → ℕ → ℕ
  W : K → Set (NodedSurface.sigma Y).S
  ε : ∀ c, (NodedSurface.sigma (Y' c)).S → (NodedSurface.sigma Y).S
  U : S → Set (NodedSurface.sigma Y).S
  placed : IsPlaced B (fun c => (⟨_, C c, hC c⟩ : Building H 3 (δ.δ 0).δ)) f col W ε U
  cyl : (⟨_, B, hB⟩ : Building H 3 (δ.δ 0).δ).CylHolomorphic
  /-- a family of `B` -/
  P : Set (NodedSurface.sigma Y).S
  F : Set (NodedSurface.sigma Y).S
  𝓕 : BuildingFamily B P F
  ρ : ℝ
  nat : 𝓕.IsNat ρ
  one : OneOnCyl B P
  N : ℕ
  L : BaseLoops B N
  hL : ∀ z z', B.orbit z = B.orbit z' → (B.orbit z).isSome → L.γ z = L.γ z'
  v₀ : (ZSp δ hB N) 0
  center : IsCenter 𝓕.𝔅 L v₀
  target : FamTarget 𝓕 L hβ v₀
  /-- its restrictions to the parts -/
  hR : ∀ c, (C c).IsRestr B (ε c)
  𝔭 : ∀ c, PieceEmbs (ε c)
  𝓕' : ∀ c, BuildingFamily (C c) (ε c ⁻¹' P) (ε c ⁻¹' F)
  κ : ∀ c, IfacePair (C c) → ℤ
  lam : ∀ c, 𝓕.DefPar →L[ℂ] (𝓕' c).DefPar
  disc : ∀ c, DiscRestr (𝓕' c).𝔅 𝓕.𝔅 (ε c)
  κ_zero : ∀ c z, B.IsIface (ε c z.1.1) (ε c z.1.2) → κ c z = 0
  q : ∀ c, (𝓕.S.G c).𝔡.E ≃ₗ[ℂ] (markedPieces B P c).H1
  defr : ∀ c, DefRestr q (𝔭 c) (lam c)
  target' : ∀ c, FamTarget (𝓕' c) (L.restr hL (hR c) (hC c)) hβ ((hR c).resZ (hC c) hB (κ c) v₀)
  /-- the factors of the discs at the ends of the trivial cylinders -/
  Λ : (NodedSurface.sigma Y).S → (NodedSurface.sigma Y).S → ℂ
  Λ_ne : ∀ q p, Λ q p ≠ 0
  factor : ∀ v : ∀ c, (𝓕.S.G c).𝔡.E, (∀ c, v c ∈ (𝓕.S.G c).𝔡.V) → ∀ q p, B.IsCylPair q p → ∃ (φ φ' : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ) (d₁ d₂ : ℂ),
    (MultiDisks.withK fun c => (𝓕.S.G c).𝔡.j (v c)).IsCylCoord q p φ φ' ∧ d₁ ≠ 0 ∧ d₂ ≠ 0 ∧ d₁ * d₂ = Λ q p ∧ (∀ w : ℂ, ‖w‖ < 1 → (𝓕.𝔅.chart q).symm w = φ.symm (w / d₁)) ∧ ∀ w : ℂ, ‖w‖ < 1 → (𝓕.𝔅.chart p).symm w = φ'.symm (w / d₂)
  /-- the parameters of the interfaces of `B` -/
  r : ℕ → Fin B.top → ℝ
  r_nonneg : ∀ i m, 0 ≤ r i m ∧ r i m < 1
  r_pos : ∀ᶠ i in (𝒰 : Filter ℕ), ∀ m, 0 < r i m
  r_lim : Tendsto r 𝒰 (𝓝 0)
  /-- the convergence of the sequences in the restricted families -/
  conv : ∀ c, FamConv (𝓕' c) (L.restr hL (hR c) (hC c)) β ((hR c).resZ (hC c) hB (κ c) v₀) (𝒰 : Filter ℕ) (z c)
  conv_r : ∀ c, ∀ᶠ i in (𝒰 : Filter ℕ), (conv c).r i = fun j : Fin (C c).top => chainPar (r i) (f c j) (f c (j + 1))
  /-- the level of the lowest floor -/
  base : ℕ → ℝ
  lev : ∀ c, ∀ᶠ i in (𝒰 : Filter ℕ), ∃ σ, (conv c).IsLev i σ ∧ ∀ (j : Fin ((C c).top + 1)) (m : Fin (B.top + 1)), (m : ℕ) = f c j → σ j = base i + gluedShift (r i) m

/-- **Such data exist**, and every piece of `B` is a piece of a limit `y_c`. -/
theorem exists_interleaveData [CompactSpace Q] [Finite K] [Nonempty K] [Finite S] {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {z : K → ℕ → Building H 3 (δ.δ 0).δ} (col : S → orbits H) {β : ℝ → ℝ} (hβ : IsCutoff β)
    (hz : ∀ c i, (z c i).data.top = 0) {y : K → Building H 3 (δ.δ 0).δ} (hy : ∀ c, (y c).CylHolomorphic)
    (hlim : ∀ c, Tendsto (fun i => buildingClass δ (z c i)) 𝒰 (@nhds _ (orbitTop (buildingsData δ).compatible (buildingsData δ).cover) (buildingClass δ (y c)))) :
    ∃ D : InterleaveData 𝒰 z col hβ, ∀ b : (⟨_, D.B, D.hB⟩ : Building H 3 (δ.δ 0).δ).floorPieces, ∃ (c : K) (b' : (y c).floorPieces), buildingClass δ ((⟨_, D.B, D.hB⟩ : Building H 3 (δ.δ 0).δ).piece b) = buildingClass δ ((y c).piece b') := by
  classical
  -- the sequences in charts at the limits
  have hX : ∀ c, ∃ X : ChartData δ, Nonempty (Building.Iso (⟨_, X.B, X.hB⟩ : Building H 3 (δ.δ 0).δ) (y c)) ∧ X.IsFull := fun c => by
    obtain ⟨X, -, h1, -, h2⟩ := (y c).exists_full_chartData δ hβ
    exact ⟨X, h1, h2⟩
  let X : K → ChartData δ := fun c => (hX c).choose
  have hX1 : ∀ c, Nonempty (Building.Iso (⟨_, (X c).B, (X c).hB⟩ : Building H 3 (δ.δ 0).δ) (y c)) := fun c => (hX c).choose_spec.1
  have hX3 : ∀ c, (X c).IsFull := fun c => (hX c).choose_spec.2
  clear_value X
  have hC0 : ∀ c, Nonempty (FamConv (X c).𝓕 (X c).L (X c).β (X c).v₀ (𝒰 : Filter ℕ) (z c)) := fun c => by
    obtain ⟨Φ⟩ := hX1 c
    obtain ⟨C⟩ := ChartConv.nonempty_of_ultrafilter (hX3 c) h𝒰 (αs := z c) (by rw [buildingClass_eq.2 ⟨Φ⟩]; exact hlim c)
    exact ⟨C.toFamConv⟩
  let C0 := fun c => (hC0 c).some
  let Φ := fun c => (hX1 c).some
  have htop : ∀ c, ∀ᶠ i in (𝒰 : Filter ℕ), (z c i).data.top = 0 := fun c => .of_forall (hz c)
  choose σ hσ using fun c => (C0 c).exists_isLev (htop c)
  -- the classes of the levels
  let T0 : Type := Σ c, Fin ((X c).B.top + 1)
  have : Nonempty T0 := ⟨⟨Classical.arbitrary K, 0⟩⟩
  obtain ⟨M, ⟨Sc⟩⟩ := exists_scales 𝒰 (fun (t : T0) i => σ t.1 i t.2)
  let d : ∀ c, ℕ → ℝ := fun c j => if h : j < (X c).B.top + 1 then Sc.d ⟨c, ⟨j, h⟩⟩ else 0
  let f : K → ℕ → ℕ := fun c j => if h : j < (X c).B.top + 1 then Sc.f ⟨c, ⟨j, h⟩⟩ else j
  have hf : ∀ c (j : Fin ((X c).B.top + 1)), f c j = Sc.f ⟨c, j⟩ := fun c j => dif_pos j.2
  have hd : ∀ c (j : Fin ((X c).B.top + 1)), d c j = Sc.d ⟨c, j⟩ := fun c j => dif_pos j.2
  have hr0 := fun c => (C0 c).eventually_ne_zero (htop c)
  have hmono : ∀ c, StrictMono fun j : Fin ((X c).B.top + 1) => Sc.f ⟨c, j⟩ := fun c => Sc.strictMono (fun j => ⟨c, j⟩) (ρ := (C0 c).r)
    (by filter_upwards [hr0 c, (C0 c).r_nonneg] with i h1 h2 m using (h2 m).lt_of_ne' (h1 m)) (C0 c).r_lim (by filter_upwards [hσ c, hr0 c] with i h1 h2 m using h1.diff h2 m)
  -- the building
  let y' : K → Building H 3 (δ.δ 0).δ := fun c => Building.raise ⟨_, (X c).B, (X c).hB⟩ (δ.δ 0).pos (d c)
  have hΦ' : ∀ c, Building.Iso (y c) (y' c) := fun c => (Φ c).symm.trans (Building.raiseIso _ (δ.δ 0).pos (d c))
  have hy' : ∀ c, (y' c).CylHolomorphic := fun c => (hy c).iso (hΦ' c)
  have hsurj : ∀ m ≤ M, ∃ c, ∃ j ≤ (y' c).data.top, f c j = m := fun m hm => by
    rcases h : Sc.rep ⟨m, Nat.lt_succ_of_le hm⟩ with ⟨c, j⟩
    refine ⟨c, j, Nat.le_of_lt_succ j.2, ?_⟩
    rw [hf c j, ← h, Sc.f_rep]
  let T : Pattern y' S := ⟨M, f, fun c i j hij hj => by
      have h1 : i < (X c).B.top + 1 := by have : j ≤ (X c).B.top := hj; omega
      have h2 : j < (X c).B.top + 1 := Nat.lt_succ_of_le hj
      rw [show f c i = Sc.f ⟨c, ⟨i, h1⟩⟩ from dif_pos h1, show f c j = Sc.f ⟨c, ⟨j, h2⟩⟩ from dif_pos h2]
      exact hmono c (show (⟨i, h1⟩ : Fin _) < ⟨j, h2⟩ from hij), fun c => by
      rw [show f c (y' c).data.top = _ from dif_pos (Nat.lt_succ_self (X c).B.top)]
      exact Nat.le_of_lt_succ (Fin.is_lt _), hsurj, col⟩
  obtain ⟨I, fI, Y, B, hB, W, ε, U, t1, t2, t3, t4⟩ := exists_placed hy' T
  -- the levels, for the floors of `B`
  obtain ⟨Sc', s1, s2⟩ : ∃ Sc' : Scales 𝒰 (fun (t : T0) i => σ t.1 i t.2) B.top, Sc'.d = Sc.d ∧ ∀ t, (Sc'.f t : ℕ) = Sc.f t := by
    have h1 : B.top = M := t1
    generalize B.top = M' at h1
    subst h1
    exact ⟨Sc, rfl, fun _ => rfl⟩
  obtain ⟨r, r1, r2, r3⟩ := Sc'.exists_par
  let C : ∀ c, BuildingData H (NodedSurface.sigma (X c).Y) := fun c => (y' c).data
  have hC : ∀ c, (C c).IsBuilding 3 (δ.δ 0).δ := fun c => (y' c).isBuilding
  have hR : ∀ c, (C c).IsRestr B (ε c) := fun c => (t3.drop c).isRestr (t3.range c) hB (hC c)
  -- the family
  obtain ⟨P, F, 𝓕, ρ, q, k1, k2, -, k4⟩ := exists_family_with_parts hB hC hR (fun c y y' h => (t3.drop c).fst_eq y y' h) (fun c y => (t3.drop c).trivial y) (U := fun _ => univ) fun _ => univ_mem
  obtain ⟨N, L, hL⟩ := exists_baseLoops_orbit hB
  obtain ⟨v₀, hv⟩ := SFT.exists_center 𝓕.𝔅 L hB
  obtain ⟨⟨𝔗⟩, k5⟩ := k4 L hL hβ hv
  choose 𝔭 𝓕' κ lam a1 a2 a3 a5 using k5
  obtain ⟨Λ, l1, l2⟩ := k1.exists_factor k2 hB
  -- the sequences in the restricted families
  choose C1 σ1 b1 b2 using fun c => (a5 c).some.exists_change_levels (X c).hβ (X c).h₀ (Building.raiseIso ⟨_, (X c).B, (X c).hB⟩ (δ.δ 0).pos (d c)) h𝒰 (C0 c) (hσ c) (htop c)
  let g : ∀ c, Fin ((C c).top + 1) → Fin (B.top + 1) := fun c j => Sc'.f ⟨c, j⟩
  have hg : ∀ c (j : Fin ((C c).top + 1)), (g c j : ℕ) = f c j := fun c j => (s2 _).trans (hf c j).symm
  let lm : ℕ → Fin (B.top + 1) → ℝ := fun i m => σ (Sc'.rep m).1 i (Sc'.rep m).2
  let e : ∀ c, ℕ → Fin ((C c).top + 1) → ℝ := fun c i j => σ1 c i j - lm i (g c j)
  have he : ∀ c, Tendsto (e c) (𝒰 : Filter ℕ) (𝓝 0) := fun c => tendsto_pi_nhds.2 fun j => by
    obtain ⟨w, hw, hwj⟩ := exists_notMem_deep (X c).𝓕.𝔅 (X c).hB j
    have h1 := b2 c w hw
    have h2 : Tendsto (fun i => σ c i j - lm i (g c j)) (𝒰 : Filter ℕ) (𝓝 (Sc'.d ⟨c, j⟩)) := Sc'.tendsto ⟨c, j⟩
    have h3 : (X c).B.a w - (C c).a w = -Sc'.d ⟨c, j⟩ := by
      change (X c).B.a w - ((X c).B.a w + d c ((X c).B.floor w)) = _
      rw [show (X c).B.floor w = (j : ℕ) from congrArg Fin.val hwj, hd c j, s1]; ring
    have h4 : Tendsto (fun i => σ1 c i j - σ c i j) (𝒰 : Filter ℕ) (𝓝 (-Sc'.d ⟨c, j⟩)) := by
      rw [← h3, ← hwj]; exact h1
    have h5 := h4.add h2
    rw [neg_add_cancel] at h5
    exact h5.congr fun i => by simp only [e]; ring
  have hle : ∀ c (j : Fin (C c).top), f c j < f c (j + 1) ∧ f c (j + 1) ≤ B.top := fun c j => by
    refine ⟨T.mono c _ _ (Nat.lt_succ_self _) (Nat.succ_le_of_lt j.2), ?_⟩
    have h1 := hg c j.succ
    rw [Fin.val_succ] at h1
    exact h1 ▸ Nat.le_of_lt_succ (g c j.succ).2
  let ρ' : ∀ c, ℕ → Fin (C c).top → ℝ := fun c i j => chainPar (r i) (f c j) (f c (j + 1))
  have hrp : ∀ᶠ i in (𝒰 : Filter ℕ), ∀ m, 0 < r i m := r3.mono fun i h m => (h.1 m).1
  have hρ : ∀ c, ∀ᶠ i in (𝒰 : Filter ℕ), ∀ m, 0 < ρ' c i m := fun c => hrp.mono fun i h m => by
    refine (chainPar_nonneg (fun m => (r1 i m).1) (fun m => (r1 i m).2) _ _).lt_of_ne' fun h0 => ?_
    obtain ⟨m', -, -, h1⟩ := (chainPar_eq_zero_iff (fun m => (r1 i m).1) (fun m => (r1 i m).2) _ _).1 h0
    exact (h m').ne' h1
  have hρl : ∀ c, Tendsto (ρ' c) (𝒰 : Filter ℕ) (𝓝 0) := fun c => tendsto_pi_nhds.2 fun j => tendsto_chainPar (.of_forall fun i m => (r1 i m).1) r2 (hle c j).1 (hle c j).2
  have hr1 := fun c => (C1 c).eventually_ne_zero (htop c)
  have hdiff : ∀ c, ∀ᶠ i in (𝒰 : Filter ℕ), ∀ m : Fin (C c).top, e c i m.succ - e c i m.castSucc = expProfile ((C1 c).r i m) - expProfile (ρ' c i m) := fun c => by
    filter_upwards [b1 c, hr1 c, r3, hρ c] with i h1 h2 h3 h4 m
    have h5 := h1.diff h2 m
    have h6 : g c m.castSucc ≤ g c m.succ := by
      rw [Fin.le_def, hg, hg, Fin.val_castSucc, Fin.val_succ]; exact (hle c m).1.le
    have h7 : profSum (r i) (g c m.castSucc) (g c m.succ) = lm i (g c m.succ) - lm i (g c m.castSucc) := h3.2 _ _ h6
    rw [hg, hg, Fin.val_castSucc, Fin.val_succ, ← expProfile_chainPar (fun m => (r1 i m).1) (fun m => (r1 i m).2) (h4 m).ne'] at h7
    change σ1 c i m.succ - lm i _ - (σ1 c i m.castSucc - lm i _) = _ - expProfile (chainPar (r i) (f c m) (f c (m + 1)))
    rw [h7, ← h5]; ring
  choose C2 d1 d2 d3 d4 d5 using fun c => (C1 c).reshift hβ (hr1 c) (hρ c) (hρl c) (he c) (hdiff c)
  have hlev : ∀ c, ∀ᶠ i in (𝒰 : Filter ℕ), ∃ σ', (C2 c).IsLev i σ' ∧ ∀ (j : Fin ((C c).top + 1)) (m : Fin (B.top + 1)), (m : ℕ) = f c j → σ' j = lm i 0 + gluedShift (r i) m := fun c => by
    filter_upwards [b1 c, hr1 c, hρ c, hdiff c, d1 c, d4 c, d5 c, r3] with i h1 h2 h3 h4 h5 h6 h7 h8
    have h0 : ∀ j, gluedShift ((C1 c).r i) j - gluedShift ((C2 c).r i) j = e c i j - e c i 0 := fun j => by
      rw [h5]; exact FamConv.gluedShift_diff h2 (fun m => (h3 m).ne') h4 j
    have h9 : (C2 c).IsLev i fun j => σ1 c i j - e c i j := FamConv.IsLev.reshift h1 h6 h0 h7
    refine ⟨fun j => σ1 c i j - e c i j, h9, fun j m hm => ?_⟩
    obtain rfl : m = g c j := Fin.ext (hm.trans (hg c j).symm)
    have h9 := gluedShift_sub (r i) 0 (g c j) (Fin.zero_le _) fun m _ _ => ((h8.1 m).1).ne'
    have h10 : profSum (r i) ((0 : Fin (B.top + 1)) : ℕ) (g c j) = lm i (g c j) - lm i 0 := h8.2 _ _ (Fin.zero_le _)
    rw [h10, gluedShift_zero, sub_zero] at h9
    change σ1 c i j - (σ1 c i j - lm i (g c j)) = lm i 0 + gluedShift (r i) (g c j)
    rw [h9]; ring
  refine ⟨{
      I := I, fI := fI, Y := Y, B := B, hB := hB, I' := fun c => (X c).I, fI' := fun c => (X c).fintypeI, Y' := fun c => (X c).Y, C := C, hC := hC, f := f, W := W, ε := ε, U := U, placed := t3, cyl := t2
      P := P, F := F, 𝓕 := 𝓕, ρ := ρ, nat := k1, one := k2, N := N, L := L, hL := hL, v₀ := v₀, center := hv, target := 𝔗, hR := hR, 𝔭 := 𝔭, 𝓕' := 𝓕', κ := κ, lam := lam, disc := a1, κ_zero := a2, q := q, defr := a3, target' := fun c => (a5 c).some, Λ := Λ, Λ_ne := l1, factor := l2
      r := r, r_nonneg := r1, r_pos := hrp, r_lim := r2, conv := C2, conv_r := d1, base := fun i => lm i 0, lev := hlev }, fun b => ?_⟩
  · obtain ⟨c, b', h⟩ := t4 b
    obtain ⟨κ', -, h2⟩ := Building.exists_piecesEquiv (hΦ' c).symm
    obtain ⟨g', -⟩ := h2 b'
    exact ⟨c, κ' b', h.trans (buildingClass_eq.2 ⟨g'⟩)⟩

end SFT
