import SFT.Orientation.NeckMapOr
import SFT.Orientation.NeckWords

/-!
# The orientation of a glued map and the sign of a joined building

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 15 and §18.3.

A building with two floors is joined from its floors, and a map is glued from it by long necks at the interface. The punctures of the two floors and of the glued map are ordered as in the decorations of the three buildings.

* **`Building.IsLetters.exists_exp_floors`**: the exponent of `NeckSurf.mapOr_glued_floors` for these orders; with the exponents of the trivial cylinders it gives `faceSign`.
* **`Orientation.NeckSurf.read_glued_letters`**: `NeckSurf.read_glued_floors` with this exponent.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold.CylinderSobolev SFT.Fredholm

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

section Words

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

namespace Building

open Weyl

variable {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} {bp : orbits H → Q}
  {v u β : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : PMatching v u}
  {f : Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) β} {d : Deco bp v} {d' : Deco bp u} {e : Deco bp β} {φ : CylLetter (v.dom.S ⊕ u.dom.S) → β.dom.S}

/-- **The words at the necks of two floors.** `i₂`, `i₁` and `k` are the maps from the punctures of the upper floor, of the lower floor and of the glued surface to those of the disjoint union, `l₂`, `l₁`, `l` the orders of these punctures given by the letters. The two orders which `NeckSurf.mapOr_glued_floors` compares are permutations of each other, and its exponent `m` satisfies `(-1)^{m + k_u + k_v} = faceSign`. -/
theorem IsLetters.exists_exp_floors (h : IsLetters f d d' φ) (he : (freeWord M d d').map φ = e.ends) (par : orbits H → ZMod 2) {Γ A₂ A₁ A : Type*} {pt : Γ → β.dom.S} (hi : Injective pt) {ϖ : Γ → ZMod 2} (hϖ : ∀ x, ϖ x = ptPar par β (pt x))
    {N : ℕ} {x : Bool → Fin N → Γ} (hx : ∀ i, β.data.IsIface (pt (x true i)) (pt (x false i))) (hinj : Injective (x true)) (hall : ∀ z z', β.data.IsIface z z' → ∃ i, pt (x true i) = z)
    {i₂ : A₂ → Γ} {i₁ : A₁ → Γ} {k : A → Γ} {l₂ : List A₂} {l₁ : List A₁} {l : List A} (hl₂ : l₂.map (fun y => pt (i₂ y)) = (uppWord M d d').map φ) (hl₁ : l₁.map (fun y => pt (i₁ y)) = (lowWord M d d').map φ) (hl : l.map (fun y => pt (k y)) = e.ends) :
    (l₂.map i₂ ++ l₁.map i₁).reverse.Perm (l.reverse.map k ++ Orientation.pairList x) ∧ ∃ m : ℕ, (m : ZMod 2) = koszulExp ϖ (l₂.map i₂ ++ l₁.map i₁).reverse (l.reverse.map k ++ Orientation.pairList x) ∧
      ∀ {Γ₂ Γ₁ : Type*} {pt₂ : Γ₂ → β.dom.S} {pt₁ : Γ₁ → β.dom.S} (_ : Injective pt₂) (_ : Injective pt₁) {ϖ₂ : Γ₂ → ZMod 2} {ϖ₁ : Γ₁ → ZMod 2} (_ : ∀ y, ϖ₂ y = ptPar par β (pt₂ y)) (_ : ∀ y, ϖ₁ y = ptPar par β (pt₁ y))
        {l₂ l₂' : List Γ₂} {l₁ l₁' : List Γ₁} (_ : l₂.map pt₂ = (uppWord M d d').map φ) (_ : l₂'.map pt₂ = (uppSplit M d d').map φ) (_ : l₁.map pt₁ = (lowWord M d d').map φ) (_ : l₁'.map pt₁ = (lowSplit M d d').map φ)
        {ku kv : ℕ} (_ : (ku : ZMod 2) = koszulExp ϖ₂ l₂ l₂') (_ : (kv : ZMod 2) = koszulExp ϖ₁ l₁ l₁'), (-1 : ℚ) ^ (m + (ku + kv)) = faceSign M d d' par := by
  have hw : (l₂.map i₂ ++ l₁.map i₁).reverse.map pt = ((uppWord M d d' ++ lowWord M d d').map φ).reverse := by
    rw [List.map_reverse, List.map_append, List.map_append, List.map_map, List.map_map, ← hl₂, ← hl₁]; rfl
  have hl' : (l.reverse.map k).map pt = e.ends.reverse := by rw [List.map_map, List.map_reverse, ← hl]; rfl
  refine ⟨(h.koszulExp_necks he par hi hϖ hx hinj hall hw hl').1, (koszulExp ϖ (l₂.map i₂ ++ l₁.map i₁).reverse (l.reverse.map k ++ Orientation.pairList x)).val, ZMod.natCast_zmod_val _, ?_⟩
  intro Γ₂ Γ₁ pt₂ pt₁ h₂ h₁ ϖ₂ ϖ₁ p₂ p₁ m₂ m₂' m₁ m₁' q₂ q₂' q₁ q₁' ku kv hku hkv
  exact h.neg_one_pow_necks he par hi h₂ h₁ hϖ p₂ p₁ hx hinj hall hw hl' q₂ q₂' q₁ q₁' (ZMod.natCast_zmod_val _) hku hkv

end Building

end Words

namespace Orientation

open EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame Building Weyl

namespace NeckSurf

attribute [local instance 2000] completeSpace_kerLoops

section Maps

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X X' : NodedSurface} {W : EndSystem X} {W' : EndSystem X'} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Ψ : Q → ι → ℝ} {𝒜 : Ambient J Ψ}
  {a : X.S → ℝ} {u : X.S → Q} {a' : X'.S → ℝ} {u' : X'.S → Q} {h : W.IsSmoothCylMap J.Jtilde a u} {h' : W'.IsSmoothCylMap J.Jtilde a' u'} {ℓ m : ℕ}
  [DecidableEq W.Γ] [Fintype W.Γ] [DecidableEq W'.Γ] [Fintype W'.Γ]
  {s : SurfLoc (mapBundle 𝒜 h) (mapBundle 𝒜 h') (mapTerm 𝒜 a u) (mapTerm 𝒜 a' u')} {c : X.S → ℝ} (hc : IsLocallyConstant c) (ha : ∀ y ∈ s.τ.source, y ∉ W'.pts → a' y = a (s.τ y) + c (s.τ y)) (hu : ∀ y ∈ s.τ.source, y ∉ W'.pts → u' y = u (s.τ y))
  {𝒪 : OrbitData W J a u} {d : WeightSelector J} {𝔉 : OrbitFrames d (ℓ + m)} (hℓ : 2 ≤ ℓ) (hU : 𝒪.Uses 𝔉 m) {M : ℕ} {R : Fin M → ℝ} {δ : Fin M → ℝ}
  {Φ : Bool → Fin M → (mapBundle 𝒜 h).Frame (SumV (GWMemoir.StdE (n - 1))) (mapTerm 𝒜 a u)} {N : NeckSurf s Φ (fun _ => sumCS (stdCS (n - 1))) R} {x : Bool → Fin M → W.Γ} (L : EndFrames 𝒜 h 𝒪) (hL : ∀ b i, L.Θ (x b i) = Φ b i)
  (h1 : ∀ i, 𝒪.ε (x true i) = 1) (h2 : ∀ i, 𝒪.ε (x false i) = -1) (hP : ∀ i, 𝒪.at_ (x false i) = 𝒪.at_ (x true i))
  {S : Fin M → SmLoop (SumV (GWMemoir.StdE (n - 1)))} [∀ i, FiniteDimensional ℝ (kerLoops (sumCS (stdCS (n - 1))) (S i).1)] (hS : S = fun i => sumSmLoop (𝔉.loop (𝒪.at_ (x true i)))) (h0 : ∀ i, (0 : ℝ) ∉ specSet (Fredholm.asymOp (stdCS (n - 1)) (𝔉.loop (𝒪.at_ (x true i))).1))
  {hδ : ∀ i, 0 ≤ δ i} {eδ : ∀ b i, W.w m (Φ b i).x = δ i} {ρ θ : ℝ → ℝ} {hM : NeckMatrix ρ θ} {hp : ∀ i, 0 < δ i} {gap : ∀ i, ∀ ν ∈ specSet (Fredholm.asymOp (sumCS (stdCS (n - 1))) (S i).1), |ν| ≤ δ i → ν = 0}

variable {δb : WeightSequence J}

set_option maxHeartbeats 3200000 in
include hc ha hu hL h1 h2 hP in
/-- **The orientation of a map glued from the two floors of a joined building, read by a stabilization**, for the orders of the punctures given by the decorations. The exponent `j` satisfies `(-1)^{j + k_u + k_v} = faceSign` if `k_u` and `k_v` are exponents which split off the trivial cylinders of the floors. -/
theorem read_glued_letters (w₀ : N.Wide) (hR : ∀ i, 7 ≤ R i) {𝒪' : OrbitData W' J a' u'} (hU' : 𝒪'.Uses 𝔉 m) (hϑ : ∀ i, Angle (s.τ.trans (𝒪.φ (N.allEnds.f i))) (𝒪'.φ i) 0)
    {β σ : Csts (fun _ => sumCS (stdCS (n - 1))) S →L[ℝ] (sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m} (hβ : N.IsCst (isMatched_mapBundle 𝒜 h) hℓ β) (hσ : ∀ k b i, ∀ y ∈ cap (Φ b i) (R i - 6), sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m y (σ k) = 0)
    {Z : Set X.S} (hZ : IsOpen Z) (hZ1 : ∀ i, (N.allEnds.f i).1 ∈ Z) (hZ0 : ∀ y ∈ Z, ∀ k, sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m y ((β + σ) k) = 0)
    {lam : ∀ i, Mdl.Sp (SumV (GWMemoir.StdE (n - 1))) (ℓ + m + 1) (hδ i) →L[ℝ] kerLoops (sumCS (stdCS (n - 1))) (S i).1} (hlam : lam = fun i => avgL (J := sumCS (stdCS (n - 1))) (Mdl.bas (SumV (GWMemoir.StdE (n - 1)))) (ℓ + m + 1) (hδ i) (S i).2.2)
    {T : (Csts (fun _ => sumCS (stdCS (n - 1))) S × (sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) ≃L[ℝ] ((sec (isMatched_mapBundle 𝒜 h') (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × Anti (fun _ => sumCS (stdCS (n - 1))) S (ℓ + m + 1) hδ}
    (hT : N.GlueS hδ (isMatched_mapBundle 𝒜 h) (isMatched_mapBundle 𝒜 h') hℓ eδ hM lam β T)
    {T' : (((mapBundle 𝒜 h).sp ℓ hℓ) m) ≃L[ℝ] (((mapBundle 𝒜 h').sp ℓ hℓ) m) × AntiF (fun _ => SumV (GWMemoir.StdE (n - 1))) (ℓ + m) hδ} (hT' : N.GlueF hδ hℓ eδ hM T')
    {c₀ : Csts (fun _ => sumCS (stdCS (n - 1))) S →L[ℝ] (((mapBundle 𝒜 h).sp ℓ hℓ) m)} (t : Near T T' (colsOp c₀ (floorSec 𝒜 h 𝒪.hasOrbitEnds hℓ m)) (prodOp (floorSec 𝒜 h' 𝒪'.hasOrbitEnds hℓ m) (antiAll (J := fun _ => sumCS (stdCS (n - 1))) (hδ := hδ) (S := S) hp gap (ℓ + m))))
    {l : List W'.Γ} (hl : l.Nodup) (hl' : ∀ i, i ∈ l) (𝒰 : W.Partition Bool) [∀ i, DecidableEq (𝒰.sys i).Γ] [∀ i, Fintype (𝒰.sys i).Γ] {lw : ∀ i, List (𝒰.sys i).Γ} (hn : ∀ i, (lw i).Nodup) (hn' : ∀ i y, y ∈ lw i)
    -- the letters of the joined building; `pt` takes the punctures of `X` to those of the building
    {vb ub βb : Building H 3 (δb.δ 0).δ} {hv : vb.data.top = 0} {hub : ub.data.top = 0} {Mb : PMatching vb ub} {bp : orbits H → Q}
    {fb : Building.Iso (Building.join le_rfl (δb.δ 0).pos (δb.δ 0).lt hv hub Mb) βb} {db : Deco bp vb} {db' : Deco bp ub} {eb : Deco bp βb} {φ : CylLetter (vb.dom.S ⊕ ub.dom.S) → βb.dom.S} (hφ : IsLetters fb db db' φ) (he : (freeWord Mb db db').map φ = eb.ends)
    {pt : W.Γ → βb.dom.S} (hi : Injective pt) {par : orbits H → ZMod 2} (hpar : ∀ y, ptPr 𝒪 𝔉 y = Building.ptPar par βb (pt y))
    (hx : ∀ i, βb.data.IsIface (pt (x true i)) (pt (x false i))) (hall : ∀ z z', βb.data.IsIface z z' → ∃ i, pt (x true i) = z)
    (hlu : (lw true).map (fun y => pt (Partition.IsSplit.pt 𝒰 true y)) = (uppWord Mb db db').map φ) (hll : (lw false).map (fun y => pt (Partition.IsSplit.pt 𝒰 false y)) = (lowWord Mb db db').map φ) (hle : l.map (fun i => pt (N.allEnds.f i)) = eb.ends)
    {c₂ : Csts (fun _ => sumCS (stdCS (n - 1))) S →L[ℝ] (((mapBundle 𝒜 (h.restr (𝒰.sat true) (hU := 𝒰.closed true))).sp ℓ hℓ) m)} {c₁ : Csts (fun _ => sumCS (stdCS (n - 1))) S →L[ℝ] (((mapBundle 𝒜 (h.restr (𝒰.sat false) (hU := 𝒰.closed false))).sp ℓ hℓ) m)} (hc₀ : ∀ k, c₀ k = (isSplit_map 𝒜 h 𝒰).formU hℓ m (c₂ k, c₁ k))
    {C₀ N₀ : Type*} [NormedAddCommGroup C₀] [NormedSpace ℝ C₀] [FiniteDimensional ℝ C₀] [CompleteSpace C₀] [NormedAddCommGroup N₀] [NormedSpace ℝ N₀] [FiniteDimensional ℝ N₀] [CompleteSpace N₀]
    {𝒮 : Stab (Csts (fun _ => sumCS (stdCS (n - 1))) S × (sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (((mapBundle 𝒜 h).sp ℓ hℓ) m) C₀ N₀} (h𝒮 : 𝒮.Good (colsOp c₀ (floorSec 𝒜 h 𝒪.hasOrbitEnds hℓ m)))
    (h𝒮' : (𝒮.pull (stackExtE (Csts (fun _ => sumCS (stdCS (n - 1))) S) ((isSplit_map 𝒜 h 𝒰).secU (isMatched_mapBundle 𝒜 h) (fun _ => isMatched_mapBundle 𝒜 _) (hℓ.trans (Nat.le_succ ℓ)) m)) ((ContinuousLinearEquiv.prodComm ℝ _ _).trans ((isSplit_map 𝒜 h 𝒰).formU hℓ m))).Good
      (matchOp (rowOp c₁ (floorSec 𝒜 (h.restr (𝒰.sat false) (hU := 𝒰.closed false)) (𝒰.orbits 𝒪 false).hasOrbitEnds hℓ m)) (rowOp c₂ (floorSec 𝒜 (h.restr (𝒰.sat true) (hU := 𝒰.closed true)) (𝒰.orbits 𝒪 true).hasOrbitEnds hℓ m))))
    {Q' : FredholmOp ((sec (isMatched_mapBundle 𝒜 h') (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (((mapBundle 𝒜 h').sp ℓ hℓ) m)} (q : Cpt (floorSec 𝒜 h' 𝒪'.hasOrbitEnds hℓ m) Q') {𝒯 : Stab ((sec (isMatched_mapBundle 𝒜 h') (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (((mapBundle 𝒜 h').sp ℓ hℓ) m) C₀ N₀} (g : 𝒯.Good Q')
    (hr : ∀ o, Stab.read g (tr q (totGlueOr t isIso_antiAll o)) = Stab.read h𝒮 o) :
    ∃ j : ℕ, (∀ {Γ₂ Γ₁ : Type} {pt₂ : Γ₂ → βb.dom.S} {pt₁ : Γ₁ → βb.dom.S} (_ : Injective pt₂) (_ : Injective pt₁) {ϖ₂ : Γ₂ → ZMod 2} {ϖ₁ : Γ₁ → ZMod 2} (_ : ∀ y, ϖ₂ y = Building.ptPar par βb (pt₂ y)) (_ : ∀ y, ϖ₁ y = Building.ptPar par βb (pt₁ y))
        {l₂ l₂' : List Γ₂} {l₁ l₁' : List Γ₁} (_ : l₂.map pt₂ = (uppWord Mb db db').map φ) (_ : l₂'.map pt₂ = (uppSplit Mb db db').map φ) (_ : l₁.map pt₁ = (lowWord Mb db db').map φ) (_ : l₁'.map pt₁ = (lowSplit Mb db db').map φ)
        {ku kv : ℕ} (_ : (ku : ZMod 2) = Weyl.koszulExp ϖ₂ l₂ l₂') (_ : (kv : ZMod 2) = Weyl.koszulExp ϖ₁ l₁ l₁'), (-1 : ℚ) ^ (j + (ku + kv)) = faceSign Mb db db' par) ∧
      Stab.read g (sgn j (tr q (mapOr 𝒜 h' hℓ hU' hl hl'))) = Stab.read h𝒮' (stackMatchOr (cstsOr hS h0) (extOr (isExt_rowOp c₂ _) (mapOr 𝒜 _ hℓ (hU.part true) (hn true) (hn' true)) (cstsOr hS h0)) (extOr (isExt_rowOp c₁ _) (mapOr 𝒜 _ hℓ (hU.part false) (hn false) (hn' false)) (cstsOr hS h0))) := by
  have hinj : Injective (x true) := fun i i' hh => (N.eq_of_x_eq (b := true) (b' := true) (by rw [← hL, ← hL, hh])).2
  obtain ⟨e, j, hj, hs⟩ := hφ.exists_exp_floors he par hi hpar hx hinj hall hlu hll hle
  exact ⟨j, hs, read_glued_floors hc ha hu hℓ hU L hL h1 h2 hP hS h0 w₀ hR hU' hϑ hβ hσ hZ hZ1 hZ0 hlam hT hT' t hl hl' 𝒰 hn hn' e hc₀ h𝒮 h𝒮' q g hr hj⟩

end Maps

end NeckSurf

end Orientation

end SFT
