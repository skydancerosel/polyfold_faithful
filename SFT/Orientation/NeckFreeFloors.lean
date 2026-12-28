import SFT.Orientation.NeckMapOr
import SFT.Orientation.NeckBuildingSurf

/-!
# The floors of a building without nodes, with the punctures of the system of all points

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

The gluing of the necks uses the system `W.free`, in which all points with weights are punctures; the operators of the floors of a building use `W` itself. Without nodal pairs the two systems are equal, but the spaces of sections and forms over them are different types.

* `EndSystem.free_eq_self`, `endSystem_free_eq`: `W.free = W` without nodal pairs.
* `OrbitData.ofEq`: orbit data for an equal system.
* **`exists_floors_of_eq`**: isomorphisms of the sections and the forms over the two parts, which do not change the values at points, and which carry stabilizations of the matched operator, with their readings of `stackMatchOr`, from one system to the other.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold.CylinderSobolev SFT.Fredholm

noncomputable section

namespace SFT.Orientation

open EndSystem EndSystem.EndBundle NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Ψ : Q → ι → ℝ} (𝒜 : Ambient J Ψ) {a : X.S → ℝ} {u : X.S → Q} {ℓ m : ℕ} (hℓ : 2 ≤ ℓ)

omit [T2Space Q] in
/-- Without nodal pairs all points with weights are punctures. -/
theorem _root_.SFT.EndSystem.free_eq_self {W : EndSystem X} (hD : W.D = ∅) : W.free = W := by
  have h1 : W.pts = W.Γ := by
    ext x
    refine ⟨fun h => ?_, fun h => Or.inl h⟩
    rcases h with h | ⟨p, hp, -⟩
    · exact h
    · rw [hD] at hp; exact absurd hp (notMem_empty _)
  obtain ⟨Γ, D, h2, h3, h4, w, h5, h6, h7⟩ := W
  obtain rfl : D = ∅ := hD
  simp only [EndSystem.free]
  congr 1

/-- The same orbit data, for an equal system. -/
def _root_.SFT.OrbitData.ofEq {W W' : EndSystem X} (e : W' = W) (𝒪' : OrbitData W' J a u) : OrbitData W J a u := e ▸ 𝒪'

theorem _root_.SFT.OrbitData.ofEq_heq {W W' : EndSystem X} (e : W' = W) (𝒪' : OrbitData W' J a u) : HEq 𝒪' (𝒪'.ofEq e) := by subst e; rfl

theorem _root_.SFT.OrbitData.ofEq_uses {W W' : EndSystem X} (e : W' = W) {𝒪' : OrbitData W' J a u} {d : WeightSelector J} {k : ℕ} {𝔉 : OrbitFrames d k} (hU : 𝒪'.Uses 𝔉 m) : (𝒪'.ofEq e).Uses 𝔉 m := by subst e; exact hU

/-- The data at a puncture do not change. -/
theorem _root_.SFT.OrbitData.ofEq_at {W W' : EndSystem X} (e : W' = W) (𝒪' : OrbitData W' J a u) {x : W.Γ} {x' : W'.Γ} (hx : x.1 = x'.1) :
    (𝒪'.ofEq e).φ x = 𝒪'.φ x' ∧ (𝒪'.ofEq e).ε x = 𝒪'.ε x' ∧ (𝒪'.ofEq e).c x = 𝒪'.c x' ∧ (𝒪'.ofEq e).P x = 𝒪'.P x' ∧ (𝒪'.ofEq e).γ x = 𝒪'.γ x' ∧ (𝒪'.ofEq e).ψ x = 𝒪'.ψ x' := by
  subst e
  obtain rfl := Subtype.ext hx
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The sections of a part of the surface. -/
abbrev SecPart {W : EndSystem X} (h : W.IsSmoothCylMap J.Jtilde a u) (𝒰 : W.Partition Bool) (m : ℕ) (i : Bool) : Type := (sec (isMatched_mapBundle 𝒜 (h.restr (𝒰.sat i) (hU := 𝒰.closed i))) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m

/-- The forms of a part of the surface. -/
abbrev FormPart {W : EndSystem X} (h : W.IsSmoothCylMap J.Jtilde a u) (𝒰 : W.Partition Bool) (m : ℕ) (i : Bool) : Type := ((mapBundle 𝒜 (h.restr (𝒰.sat i) (hU := 𝒰.closed i))).sp ℓ hℓ) m

set_option maxHeartbeats 3200000 in
-- the statement contains the spaces of sections and forms of both systems with all their instances
/-- **The floors over two equal systems.** There are isomorphisms `s i`, `f i` of the sections and forms on the parts which do not change the values at the points. For each stabilization `𝒮'` of the matched operator over `W'` there is one over `W`, with the conditions and forms carried over by `s`, `f`, and with the same reading of `stackMatchOr`. -/
theorem exists_floors_of_eq {W W' : EndSystem X} (e : W' = W) {h : W.IsSmoothCylMap J.Jtilde a u} {h' : W'.IsSmoothCylMap J.Jtilde a u} {𝒰 : W.Partition Bool} {𝒰' : W'.Partition Bool} (hUU : 𝒰'.U = 𝒰.U)
    {𝒪 : OrbitData W J a u} {𝒪' : OrbitData W' J a u} (hO : HEq 𝒪' 𝒪) {d : WeightSelector J} {𝔉 : OrbitFrames d (ℓ + m)} (hU : 𝒪.Uses 𝔉 m) (hU' : 𝒪'.Uses 𝔉 m)
    [i₁ : ∀ i, DecidableEq (𝒰.sys i).Γ] [i₂ : ∀ i, Fintype (𝒰.sys i).Γ] [i₁' : ∀ i, DecidableEq (𝒰'.sys i).Γ] [i₂' : ∀ i, Fintype (𝒰'.sys i).Γ]
    {lw : ∀ i, List (𝒰.sys i).Γ} (hn : ∀ i, (lw i).Nodup) (hm : ∀ i y, y ∈ lw i) {lw' : ∀ i, List (𝒰'.sys i).Γ} (hn' : ∀ i, (lw' i).Nodup) (hm' : ∀ i y, y ∈ lw' i) (hlw : ∀ i, (lw i).map (fun y => 𝒰.val i y.1) = (lw' i).map fun y => 𝒰'.val i y.1)
    (K : Type) [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K] :
    ∃ (s : ∀ i, SecPart 𝒜 hℓ h' 𝒰' m i ≃L[ℝ] SecPart 𝒜 hℓ h 𝒰 m i) (f : ∀ i, FormPart 𝒜 hℓ h' 𝒰' m i ≃L[ℝ] FormPart 𝒜 hℓ h 𝒰 m i),
      (∀ i v y y', 𝒰.val i y = 𝒰'.val i y' → sev (isMatched_mapBundle 𝒜 (h.restr (𝒰.sat i) (hU := 𝒰.closed i))) (hℓ.trans (Nat.le_succ ℓ)) m y (s i v) = sev (isMatched_mapBundle 𝒜 (h'.restr (𝒰'.sat i) (hU := 𝒰'.closed i))) (hℓ.trans (Nat.le_succ ℓ)) m y' v) ∧
      (∀ i η y y', 𝒰.val i y = 𝒰'.val i y' → (mapBundle 𝒜 (h.restr (𝒰.sat i) (hU := 𝒰.closed i))).ev hℓ m y (f i η) = (mapBundle 𝒜 (h'.restr (𝒰'.sat i) (hU := 𝒰'.closed i))).ev hℓ m y' η) ∧
      ∀ {c : ∀ i, K →L[ℝ] FormPart 𝒜 hℓ h 𝒰 m i} {c' : ∀ i, K →L[ℝ] FormPart 𝒜 hℓ h' 𝒰' m i} (_ : ∀ i k, c i k = f i (c' i k)) {C N₀ : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] [NormedAddCommGroup N₀] [NormedSpace ℝ N₀] [FiniteDimensional ℝ N₀]
        {𝒮' : Stab ((SecPart 𝒜 hℓ h' 𝒰' m false × SecPart 𝒜 hℓ h' 𝒰' m true) × K) (FormPart 𝒜 hℓ h' 𝒰' m false × FormPart 𝒜 hℓ h' 𝒰' m true) C N₀}
        (h𝒮' : 𝒮'.Good (matchOp (rowOp (c' false) (floorSec 𝒜 _ (𝒰'.orbits 𝒪' false).hasOrbitEnds hℓ m)) (rowOp (c' true) (floorSec 𝒜 _ (𝒰'.orbits 𝒪' true).hasOrbitEnds hℓ m)))),
        ∃ (𝒮 : Stab ((SecPart 𝒜 hℓ h 𝒰 m false × SecPart 𝒜 hℓ h 𝒰 m true) × K) (FormPart 𝒜 hℓ h 𝒰 m false × FormPart 𝒜 hℓ h 𝒰 m true) C N₀)
          (h𝒮 : 𝒮.Good (matchOp (rowOp (c false) (floorSec 𝒜 _ (𝒰.orbits 𝒪 false).hasOrbitEnds hℓ m)) (rowOp (c true) (floorSec 𝒜 _ (𝒰.orbits 𝒪 true).hasOrbitEnds hℓ m)))),
          (∀ v₁ v₂ k, 𝒮.π ((s false v₁, s true v₂), k) = 𝒮'.π ((v₁, v₂), k)) ∧ (∀ x, 𝒮.c x = (f false (𝒮'.c x).1, f true (𝒮'.c x).2)) ∧
          ∀ κ : Or (zK K), Stab.read h𝒮 (stackMatchOr κ (extOr (isExt_rowOp (c true) _) (mapOr 𝒜 _ hℓ (hU.part true) (hn true) (hm true)) κ) (extOr (isExt_rowOp (c false) _) (mapOr 𝒜 _ hℓ (hU.part false) (hn false) (hm false)) κ)) =
            Stab.read h𝒮' (stackMatchOr κ (extOr (isExt_rowOp (c' true) _) (mapOr 𝒜 _ hℓ (hU'.part true) (hn' true) (hm' true)) κ) (extOr (isExt_rowOp (c' false) _) (mapOr 𝒜 _ hℓ (hU'.part false) (hn' false) (hm' false)) κ)) := by
  subst e
  obtain ⟨U, cl, sa, co⟩ := 𝒰
  obtain ⟨U', cl', sa', co'⟩ := 𝒰'
  obtain rfl : U' = U := hUU
  obtain rfl := eq_of_heq hO
  obtain rfl : i₁ = i₁' := Subsingleton.elim _ _
  obtain rfl : i₂ = i₂' := Subsingleton.elim _ _
  obtain rfl : lw = lw' := funext fun i => List.map_injective_iff.2 (fun y y' hy => Subtype.ext (pval_injective hy)) (hlw i)
  refine ⟨fun i => .refl ℝ _, fun i => .refl ℝ _, ?_, ?_, ?_⟩
  · intro i v y y' hy
    obtain rfl := pval_injective hy
    rfl
  · intro i η y y' hy
    obtain rfl := pval_injective hy
    rfl
  · intro c c' hc C N₀ _ _ _ _ _ _ 𝒮' h𝒮'
    obtain rfl : c = c' := funext fun i => ContinuousLinearMap.ext (hc i)
    exact ⟨𝒮', h𝒮', fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-! ## The building of a chart -/

section Chart

open BuildingDisks ChartData BuildingData

/-- **The system of a building without nodes inside the floors.** -/
theorem endSystem_free_eq {δ : WeightSequence J} (X : ChartData δ) [IsEmpty (FloorNode X.B)] : (endSystem δ X.hB).free = endSystem δ X.hB :=
  EndSystem.free_eq_self (Set.eq_empty_of_forall_notMem fun p hp => isEmptyElim (⟨p, hp⟩ : FloorNode X.B))

end Chart

end SFT.Orientation
