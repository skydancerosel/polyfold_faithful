import SFT.Building.FiniteClasses
import SFT.Invariance.BlockUnion
import SFT.Invariance.MarkedSphere
import SFT.Invariance.NormalWords
import SFT.Invariance.ProductCount

/-!
# The series of the blocks is a normally ordered exponential

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3. Let `σ` be a signed count of the blocks `b ⊔ c` (`SFT/Invariance/BlockCount.lean`) and `U = ∑ (#Aut c/#Aut(b ⊔ c)) σ(b ⊔ c) ħ^{∑(g-1)} T^A q^N p^P` its series. If the count is multiplicative over the components of the blocks, then `U = :e^F:`, where `F` is the part of `U` of the blocks with one component.

* `Building.IsSplit`: a building in two parts with the marked sphere in common. **`Building.BlockCount.IsProduct`**: the count is multiplicative, `σ(b₁ ⊔ b₂ ⊔ c) = (-1)^{|N₂||P₁|} σ(b₁ ⊔ c) σ(b₂ ⊔ c)`, for the order `N₂ N₁`, `P₂ P₁` of the ends.
* `Building.BlockCount.IsProduct.val_eq`: then the weighted word of `b ⊔ c` is the normally ordered product of those of `b_i ⊔ c` and `(b ∖ b_i) ⊔ c`.
* `Building.BlockCount.layer`: the blocks with `k` components. **`Building.BlockCount.IsProduct.layer_succ`**: `(k + 1) U_{k+1} = :F U_k:`. The factor `1/k!` of the exponential is a result, it comes from orbit and stabilizer (`Building.card_orbit`) for the automorphisms of `b ⊔ c`.
* **`Building.BlockCount.IsProduct.exists_series_eq_nexp`**: `U = :e^F:`, and `F` satisfies the conditions `WHat.ExpData`: its monomials belong to holomorphic buildings, it is even, and `F ∈ ħ⁻¹ W₊`.
* `Building.BlockCount.isProduct_product`: the condition `IsProduct` holds for the count of the constant sphere alone; `Building.BlockCount.exists_isProduct`: all hypotheses of the theorem hold for it.

**What is not proved.** That the count for a perturbation satisfies `IsProduct` is a statement on the choice of the perturbation and on the orientations, and is not treated here. The example has `F = 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n}

namespace Building

section Cut

variable {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] {δ : WeightSequence J} {α β β' a b c y y' : Building H 3 (δ.δ 0).δ} (h : β.IsMarked) (ht : β.data.top = 0) (i : β.dom.PieceIdx) (hi : i ≠ sphereIdx h)


/-! ## 1. The words -/

variable {par : orbits H → ZMod 2} {bp : orbits H → Q}

/-- The exponent of `ħ` of a block: `∑ (g - 1)` over the connected parts, without the sphere. -/
def hexp (β : Building H 3 (δ.δ 0).δ) : ℤ := β.cls.1.1.sum - Multiset.card β.cls.1.1 + 1

theorem two_hexp (hg : EndsGood β) (d : Deco bp β) : 2 * hexp β = 2 - β.inv.1.2.1 - (goodWord β d.N).length - (goodWord β d.P).length := by
  rw [hg.euler d, hexp]; ring

theorem hexp_comp_add_rest (hg : EndsGood β) {d : Deco bp β} {d₁ : Deco bp (rest h ht i hi)} {d₂ : Deco bp (comp h ht i)} (e1 : goodWord β d.N = goodWord _ d₂.N ++ goodWord _ d₁.N) (e2 : goodWord β d.P = goodWord _ d₂.P ++ goodWord _ d₁.P) :
    hexp β = hexp (comp h ht i) + hexp (rest h ht i hi) := by
  obtain ⟨g1, g2⟩ := (endsGood_iff_parts h ht i hi).1 hg
  have h0 := two_hexp hg d
  have h1 := two_hexp g1 d₂
  have h2 := two_hexp g2 d₁
  have h3 : (comp h ht i).inv.1.2.1 + (rest h ht i hi).inv.1.2.1 = β.inv.1.2.1 + 2 := congrArg (fun t => t.1.2.1) (inv_comp_add_rest h ht i hi)
  rw [e1, e2, List.length_append, List.length_append] at h0
  push_cast at h0
  linarith

theorem area_comp_add_rest : β.cls.2 = (comp h ht i).cls.2 + (rest h ht i hi).cls.2 := by
  have h3 : (comp h ht i).inv.1.1 + (rest h ht i hi).inv.1.1 = β.inv.1.1 + 0 := congrArg (fun t => t.1.1) (inv_comp_add_rest h ht i hi)
  rw [add_zero] at h3
  exact h3.symm

/-- **The sign of the empty matching.** -/
theorem faceSign_empty {v u : Building H 3 (δ.δ 0).δ} (d : Deco bp v) (d' : Deco bp u) : faceSign (emptyMatching v u) d d' par = Weyl.χ (Weyl.wpar (ptPar par u) d'.N * Weyl.wpar (ptPar par v) d.P) := by
  classical
  have nd : ∀ {α : Building H 3 (δ.δ 0).δ} (a : Deco bp α), (a.P ++ a.N).Nodup := fun {α} a => List.nodup_append.2 ⟨a.nodupP, a.nodupN, fun x hx y hy hxy =>
      Set.disjoint_left.1 α.isBuilding.neg_pos ((a.memN y).1 hy) (hxy ▸ (a.memP x).1 hx)⟩
  have hn : (d'.P.map (Sum.inr : _ → v.dom.S ⊕ u.dom.S) ++ (d'.N.map Sum.inr ++ d.P.map Sum.inl) ++ d.N.map Sum.inl).Nodup := by
    have e : (d'.P.map (Sum.inr : _ → v.dom.S ⊕ u.dom.S) ++ (d'.N.map Sum.inr ++ d.P.map Sum.inl) ++ d.N.map Sum.inl) = (d'.P ++ d'.N).map Sum.inr ++ (d.P ++ d.N).map Sum.inl := by simp
    rw [e]
    refine List.nodup_append.2 ⟨(nd d').map Sum.inr_injective, (nd d).map Sum.inl_injective, fun x hx y hy hxy => ?_⟩
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy
    exact Sum.inr_ne_inl hxy
  have hm : (d'.N.map (Sum.inr : _ → v.dom.S ⊕ u.dom.S) ++ d.P.map Sum.inl).Nodup := (List.nodup_append.1 (List.nodup_append.1 hn).1).2.1
  rw [faceSign, pairList_empty, freePos_empty, freeNeg_empty, List.nil_append, Weyl.koszul_eq]
  refine congrArg _ ?_
  have e1 : ∀ π' : v.dom.S ⊕ u.dom.S → ZMod 2, Weyl.koszulExp π' (d'.P.map Sum.inr ++ d'.N.map Sum.inr ++ d.P.map Sum.inl ++ d.N.map Sum.inl) (d'.P.map Sum.inr ++ d.P.map Sum.inl ++ d'.N.map Sum.inr ++ d.N.map Sum.inl) = Weyl.wpar π' (d'.N.map Sum.inr) * Weyl.wpar π' (d.P.map Sum.inl) := fun π' => by
    rw [show ∀ A B C D : List (v.dom.S ⊕ u.dom.S), A ++ B ++ C ++ D = A ++ (B ++ C) ++ D from fun _ _ _ _ => by simp, show ∀ A B C D : List (v.dom.S ⊕ u.dom.S), A ++ B ++ C ++ D = A ++ (B ++ C) ++ D from fun _ _ _ _ => by simp, Weyl.koszulExp_append _ _ _ List.perm_append_comm hn, Weyl.koszulExp_swap _ hm]
  refine (e1 _).trans ?_
  have e2 : ∀ (p : Prop) [Decidable p] (a : ZMod 2), (p ↔ a = 1) → (if p then (1 : ZMod 2) else 0) = a := fun p _ a hp => by
    have h0 : ∀ a : ZMod 2, a = 1 ∨ a = 0 := by decide
    split_ifs with h1
    exacts [(hp.1 h1).symm, ((h0 a).resolve_left fun h2 => h1 (hp.2 h2)).symm]
  simp only [Weyl.wpar, List.map_map]
  congr 2 <;> refine List.map_congr_left fun x _ => ?_
  · exact e2 _ (ptPar par u x) Iff.rfl
  · exact e2 _ (ptPar par v x) Iff.rfl


/-! ## 2. The terms of the series -/

open scoped NNReal

variable {K : ℝ≥0} (hN : H.IsNondegenerate)

/-- The weight of `β` times the word of its ends, `σ q^N p^P ħ^h T^A`, for the decoration `d`. -/
def val (B : DecoWeight δ par bp) (β : Building H 3 (δ.δ 0).δ) (d : Deco bp β) : Weyl.WHat (vars hN par) K := B.σ β d • Weyl.WHat.wd (vars hN par) K (goodWord β d.N) (goodWord β d.P) (hexp β) β.cls.2

variable (B : BlockCount δ par bp)

theorem toHat_wordT_smul (r : ℚ) (N P : List (Good H)) (e : ℤ) (A : ℝ) (m : Weyl.Mon (Good H)) : (r • Weyl.WHat.wd (vars hN par) K N P e A).1 m = ((r • Weyl.word (vars hN par) N P) * Weyl.mon (vars hN par) ⟨0, 0, e, A⟩).1 m := by
  rw [smul_mul_assoc]; rfl

theorem val_indep (hg : EndsGood β) (d d' : Deco bp β) : val (K := K) hN B.toDecoWeight β d' = val hN B.toDecoWeight β d := Weyl.WHat.ext fun m => by
  rw [val, val, toHat_wordT_smul, toHat_wordT_smul, B.smul_word_indep hN hg d d']

theorem val_iso (f : Iso β β') (d : Deco bp β) : val (K := K) hN B.toDecoWeight β' (d.map f) = val hN B.toDecoWeight β d := by
  have hA := Deco.Along.map f d
  have ho : ∀ L : List β.dom.S, (∀ x ∈ L, x ∈ β.data.pos ∨ x ∈ β.data.neg) → goodWord β' (L.map f.φ.φ) = goodWord β L := fun L hL => goodWord_congr (by
    rw [List.map_map]; exact List.map_congr_left fun x _ => f.orbit le_rfl (δ.δ 0).pos (δ.δ 0).lt x)
  have e1 : goodWord β' (d.map f).N = goodWord β d.N := ho _ fun x hx => Or.inr ((d.memN x).1 hx)
  have e2 : goodWord β' (d.map f).P = goodWord β d.P := ho _ fun x hx => Or.inl ((d.memP x).1 hx)
  have e3 : β'.cls = β.cls := cls_iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt
  rw [val, val, e1, e2, hexp, e3, B.iso f d (d.map f) hA.N hA.P hA.ray]; rfl

/-- **A building `β = b₁ ⊔ b₂ ⊔ c` with one floor in two parts `W₁ = b₁ ⊔ c`, `W₂ = b₂ ⊔ c`** which have the marked sphere `c` in common. `b₁`, `b₂` need not be connected and can be empty. -/
structure IsSplit (β : Building H 3 (δ.δ 0).δ) (h : β.IsMarked) (W₁ W₂ : Set β.dom.S) : Prop where
  left : β.data.IsPart W₁ 0 0
  right : β.data.IsPart W₂ 0 0
  union : W₁ ∪ W₂ = univ
  inter : W₁ ∩ W₂ = β.connSet (sphereIdx h)

/-- **The count is multiplicative** over the components of the blocks: `σ(b₁ ⊔ b₂ ⊔ c) = (-1)^{|N₂||P₁|} σ(b₁ ⊔ c) σ(b₂ ⊔ c)` for the order `N₂ N₁`, `P₂ P₁` of the ends. The buildings can have nodes. -/
structure BlockCount.IsProduct : Prop where
  /-- the marked points of a solution with one floor lie on a sphere without other special points, and no component is a trivial cylinder -/
  marked : ∀ β d, B.σ β d ≠ 0 → β.data.top = 0 → β.IsMarked
  mul : ∀ (β : Building H 3 (δ.δ 0).δ) (h : β.IsMarked), β.data.top = 0 → ∀ {W₁ W₂ : Set β.dom.S} (hW : β.IsSplit h W₁ W₂) (d₁ : Deco bp (part hW.left)) (d₂ : Deco bp (part hW.right)),
    ∃ d : Deco bp β, d.N.map β.data.orbit = d₂.N.map (part hW.right).data.orbit ++ d₁.N.map (part hW.left).data.orbit ∧ d.P.map β.data.orbit = d₂.P.map (part hW.right).data.orbit ++ d₁.P.map (part hW.left).data.orbit ∧
      B.σ β d = faceSign (emptyMatching _ _) d₁ d₂ par * B.σ _ d₁ * B.σ _ d₂

variable {B}

theorem goodWord_append_of_map {α a b : Building H 3 (δ.δ 0).δ} {L : List α.dom.S} {L₁ : List a.dom.S} {L₂ : List b.dom.S} (e : L.map α.data.orbit = L₂.map b.data.orbit ++ L₁.map a.data.orbit) : goodWord α L = goodWord b L₂ ++ goodWord a L₁ := by
  have h1 : ∀ {γ : Building H 3 (δ.δ 0).δ} (L : List γ.dom.S), goodWord γ L = (L.map γ.data.orbit).filterMap toGood := fun L => by rw [List.filterMap_map]; rfl
  rw [h1, h1, h1, e, List.filterMap_append]

/-- **The term of `β` is the normally ordered product** of those of `b_i ⊔ c` and of the rest. -/
theorem BlockCount.IsProduct.val_eq (hp : B.IsProduct) (hg : EndsGood β) (d : Deco bp β) (d₁ : Deco bp (rest h ht i hi)) (d₂ : Deco bp (comp h ht i)) :
    val (K := K) hN B.toDecoWeight β d = Weyl.WHat.nprod (val hN B.toDecoWeight (comp h ht i) d₂) (val hN B.toDecoWeight (rest h ht i hi) d₁) := by
  obtain ⟨g1, g2⟩ := (endsGood_iff_parts h ht i hi).1 hg
  have hW : β.IsSplit h (β.connSet i)ᶜ (withSphere h i) := ⟨isPart_rest h ht i hi, isPart_withSphere h ht i, (rest_union_comp h i hi).1, (rest_union_comp h i hi).2⟩
  obtain ⟨d₀, e1, e2, e3⟩ := hp.mul β h ht hW d₁ d₂
  have e1 : goodWord β d₀.N = goodWord (comp h ht i) d₂.N ++ goodWord (rest h ht i hi) d₁.N := goodWord_append_of_map e1
  have e2 : goodWord β d₀.P = goodWord (comp h ht i) d₂.P ++ goodWord (rest h ht i hi) d₁.P := goodWord_append_of_map e2
  have e3 : B.σ β d₀ = faceSign (emptyMatching (rest h ht i hi) (comp h ht i)) d₁ d₂ par * B.σ (rest h ht i hi) d₁ * B.σ (comp h ht i) d₂ := e3
  have hs : ∀ (r : ℚ) (f g : Weyl.WHat (vars hN par) K), Weyl.WHat.nprod (r • f) g = r • Weyl.WHat.nprod f g := fun r f g => by
    rw [← Weyl.WHat.M_apply, Weyl.WHat.M_smul]; rfl
  rw [val_indep hN B hg d₀ d, val, val, val, hs, Weyl.WHat.nprod_smul, Weyl.WHat.nprod_wd, smul_smul, smul_smul, ← e1, ← e2, ← hexp_comp_add_rest h ht i hi hg e1 e2, ← area_comp_add_rest h ht i hi, e3, faceSign_empty]
  congr 1
  by_cases h1 : B.σ (rest h ht i hi) d₁ = 0
  · rw [h1]; ring
  by_cases h2 : B.σ (comp h ht i) d₂ = 0
  · rw [h2]; ring
  have q1 := B.even _ _ h1
  have q2 := B.even _ _ h2
  rw [Weyl.wpar_append] at q1 q2
  have hz : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
  rw [parity_goodWord hN par fun y hy => g2 y (Or.inr ((d₁.memN y).1 hy)), parity_goodWord hN par fun y hy => g1 y (Or.inl ((d₂.memP y).1 hy)), hz _ _ q1, hz _ _ q2, mul_comm (Weyl.wpar (ptPar par (rest h ht i hi)) d₁.N)]
  ring


end Cut

/-! ## 3. The sum over the blocks with a chosen component -/

/-- A sum over the fibres of a map. -/
theorem finsum_fibres {X Y : Type*} {S : Y → ℚ} {T : X → ℚ} (hS : (support S).Finite) (hT : (support T).Finite) (π : Y → X) (c : ℚ) (h : ∀ x (s : Finset Y), (∀ q, q ∈ s ↔ S q ≠ 0 ∧ π q = x) → ∑ q ∈ s, S q = c * T x) : ∑ᶠ q, S q = c * ∑ᶠ x, T x := by
  classical
  rw [finsum_eq_sum_of_support_subset S (s := hS.toFinset) (by simp), finsum_eq_sum_of_support_subset T (s := hT.toFinset ∪ hS.toFinset.image π) (by intro x hx; simp only [Finset.coe_union, mem_union]; exact Or.inl (by simpa using hx)), Finset.mul_sum,
    ← Finset.sum_fiberwise_of_maps_to (s := hS.toFinset) (t := hT.toFinset ∪ hS.toFinset.image π) (g := π) fun q hq => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq)]
  exact Finset.sum_congr rfl fun x _ => h x _ fun q => by simp

section Layer

variable {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] {δ : WeightSequence J} {par : orbits H → ZMod 2} {bp : orbits H → Q} {β β' : Building H 3 (δ.δ 0).δ}

/-- **The number of the components of the same kind**, orbit and stabilizer: the components `j` for which there is an automorphism of `β` with `b_i ↦ b_j`. -/
theorem card_orbit (β : Building H 3 (δ.δ 0).δ) (i : β.dom.PieceIdx) : Nat.card {j // Nonempty (IsoAt (β := β) (β' := β) i j)} * Nat.card (IsoAt (β := β) (β' := β) i i) = Nat.card (Iso β β) := by
  have hf : Finite (Iso β β) := (Nat.card_pos_iff.1 (card_aut_pos le_rfl (δ.δ 0).pos (δ.δ 0).lt β)).2
  obtain ⟨x, hx⟩ := β.exists_pieceOf i
  let p : Iso β β → {j // Nonempty (IsoAt (β := β) (β' := β) i j)} := fun g => ⟨β.dom.pieceOf (g.φ.φ x), ⟨⟨g, (image_connSet_iff _ _ g).2 ⟨x, hx, rfl⟩⟩⟩⟩
  have hp : ∀ g j, p g = j ↔ g.φ.φ '' β.connSet i = β.connSet j.1 := fun g j => by
    rw [Subtype.ext_iff, image_connSet_iff]
    constructor
    · intro h; exact ⟨x, hx, h⟩
    · rintro ⟨y, hy, h⟩
      exact ((pieceOf_iso g.φ x y).2 (hx.trans hy.symm)).trans h
  have : Finite {j // Nonempty (IsoAt (β := β) (β' := β) i j)} := inferInstance
  let := Fintype.ofFinite {j // Nonempty (IsoAt (β := β) (β' := β) i j)}
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv p), Nat.card_sigma, Finset.sum_congr rfl fun j _ => ?_, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  obtain ⟨⟨g₀, h₀⟩⟩ := j.2
  refine Nat.card_congr ⟨fun g => ⟨g.1.trans g₀.symm, ?_⟩, fun g => ⟨g.1.trans g₀, ?_⟩, fun g => ?_, fun g => ?_⟩
  · have h1 := (hp g.1 j).1 g.2
    rw [image_connSet_iff]
    refine ⟨x, hx, ?_⟩
    obtain ⟨z, hz, hz'⟩ := h₀.superset (h1.subset ⟨x, hx, rfl⟩)
    change β.dom.pieceOf (g₀.φ.symm.φ (g.1.φ.φ x)) = i
    rw [← hz', g₀.φ.symm_φ_apply]; exact hz
  · rw [hp, ← h₀]
    conv_rhs => rw [← g.2]
    rw [image_image]; rfl
  · refine Subtype.ext (Iso.ext (NodedSurface.Iso.ext fun z => ?_))
    exact g₀.φ.φ.apply_symm_apply _
  · refine Subtype.ext (Iso.ext (NodedSurface.Iso.ext fun z => ?_))
    exact g₀.φ.φ.symm_apply_apply _

/-- The class of a building with one floor. -/
def oneCl (β : Building H 3 (δ.δ 0).δ) (ht : β.data.top = 0) : ClOne δ := ⟨β.toCl, by
  obtain ⟨f⟩ : Nonempty (Iso β β.toCl.out) := (toCl_eq_iff.1 (toCl_out β.toCl)).map Iso.symm
  exact f.top.trans ht⟩

theorem oneCl_iso (β : Building H 3 (δ.δ 0).δ) (ht : β.data.top = 0) : Nonempty (Iso β (oneCl β ht).1.out) := (toCl_eq_iff.1 (toCl_out β.toCl)).map Iso.symm

theorem oneCl_eq_iff (ht : β.data.top = 0) {x : ClOne δ} : oneCl β ht = x ↔ Nonempty (Iso β x.1.out) := by
  rw [Subtype.ext_iff]
  change β.toCl = x.1 ↔ _
  rw [← toCl_eq_iff, toCl_out]

theorem hasLevel_of_iso {c₀ : Building H 3 (δ.δ 0).δ} {l : ℝ} (hc : c₀.data.top = 0) (hl : c₀.HasLevel l) (h : β.IsMarked) (ht : β.data.top = 0) (e : Nonempty (Iso c₀ (sph h ht))) : ∃ l', β.HasLevel l' := by
  obtain ⟨l', h1⟩ := hl.iso e.some hc
  exact ⟨l', (HasLevel.of_agree (agree_part _) ((mark_subset_sphereIdx h).trans (range_ownIncl h ht _).superset)).2 h1⟩

namespace BlockCount

open scoped NNReal

variable {B : BlockCount δ par bp} {c₀ : Building H 3 (δ.δ 0).δ}

/-- **The marked sphere of a solution is the constant sphere.** -/
theorem IsProduct.iso_sph (hc : B.IsNormalized c₀) (hp : B.IsProduct) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α) (h : β.IsMarked) (ht : β.data.top = 0) (hσ : ∀ d, B.σ β d ≠ 0) : Nonempty (Iso c₀ (sph h ht)) := by
  have hu : β.data.IsPart univ 0 0 := h.isPart_of_isClopen ht isClopen_univ (fun _ _ _ _ => trivial) ((h.exists_sphere le_rfl (δ.δ 0).pos).imp fun _ _ => trivial)
  have hW : β.IsSplit h (β.connSet (sphereIdx h)) univ := ⟨isPart_connSet h ht _, hu, union_univ _, inter_univ _⟩
  obtain ⟨d₀, -, -, e⟩ := hp.mul β h ht hW (dec _) (dec _)
  have h1 : B.σ (sph h ht) (dec _) ≠ 0 := fun h2 => hσ d₀ (by rw [e, show B.σ (part hW.left) (dec _) = 0 from h2]; ring)
  exact hc.only _ _ h1 (inv_sph h ht)

end BlockCount

/-- **An isomorphism which maps `b_i` to `b_j`** gives isomorphisms of `b_i ⊔ c` with `b_j ⊔ c`, and of the rests. -/
theorem IsoAt.nonempty (h : β.IsMarked) (ht : β.data.top = 0) (h' : β'.IsMarked) (ht' : β'.data.top = 0) {i : β.dom.PieceIdx} {j : β'.dom.PieceIdx} (hi : i ≠ sphereIdx h) (hj : j ≠ sphereIdx h') (g : IsoAt (β := β) (β' := β') i j) :
    Nonempty (Iso (comp h ht i) (comp h' ht' j)) ∧ Nonempty (Iso (rest h ht i hi) (rest h' ht' j hj)) := by
  obtain ⟨x, hx, -⟩ := h.exists_sphere le_rfl (δ.δ 0).pos
  have hs : g.1.φ.φ '' β.connSet (sphereIdx h) = β'.connSet (sphereIdx h') := (image_connSet_iff _ _ g.1).2 ⟨x, pieceOf_eq_sphereIdx h hx, pieceOf_eq_sphereIdx h' (g.1.sphereMark.subset (mem_image_of_mem _ hx))⟩
  have e : ∀ {X : Type} (ι : X → β.dom.S), (fun y => g.1.φ.φ (ι y)) '' univ = g.1.φ.φ '' range ι := fun ι => by rw [image_univ, ← range_comp]; rfl
  refine ⟨⟨isoOfAgree (agree_part (isPart_withSphere h ht i)) (agree_part (isPart_withSphere h' ht' j)) g.1 ((e _).trans ?_)⟩, ⟨isoOfAgree (agree_part (isPart_rest h ht i hi)) (agree_part (isPart_rest h' ht' j hj)) g.1 ((e _).trans ?_)⟩⟩
  · refine (congrArg _ (range_compIncl h ht i)).trans (Eq.trans ?_ (range_compIncl h' ht' j).symm)
    rw [withSphere, image_union, g.2, hs]; rfl
  · refine (congrArg _ (range_restIncl h ht i hi)).trans (Eq.trans ?_ (range_restIncl h' ht' j hj).symm)
    exact (image_compl_eq (f := g.1.φ.φ) g.1.φ.φ.bijective).trans (congrArg _ g.2)

theorem endsGood_iso (f : Iso β β') : EndsGood β' ↔ EndsGood β := by
  have key : ∀ {β β' : Building H 3 (δ.δ 0).δ} (f : Iso β β'), EndsGood β → EndsGood β' := fun f h x hx => by
    obtain ⟨z, hz, rfl⟩ : ∃ z, (z ∈ _ ∨ z ∈ _) ∧ f.φ.φ z = x := by
      rcases hx with hx | hx
      · rw [← f.pos] at hx; obtain ⟨z, hz, e⟩ := hx; exact ⟨z, Or.inl hz, e⟩
      · rw [← f.neg] at hx; obtain ⟨z, hz, e⟩ := hx; exact ⟨z, Or.inr hz, e⟩
    obtain ⟨g, hg⟩ := h z hz
    exact ⟨g, (f.orbit le_rfl (δ.δ 0).pos (δ.δ 0).lt z).trans hg⟩
  exact ⟨key f.symm, key f⟩

theorem top_rest (h : β.IsMarked) (ht : β.data.top = 0) (i : β.dom.PieceIdx) (hi : i ≠ sphereIdx h) : (rest h ht i hi).data.top = 0 := Nat.sub_self _

/-- The class of `b_i ⊔ c`. -/
def compCl (h : β.IsMarked) (ht : β.data.top = 0) (i : β.dom.PieceIdx) : ClOne δ := oneCl (comp h ht i) (top_comp h ht i)

/-- The class of the building without `b_i`. -/
def restCl (h : β.IsMarked) (ht : β.data.top = 0) (i : β.dom.PieceIdx) (hi : i ≠ sphereIdx h) : ClOne δ := oneCl (rest h ht i hi) (top_rest h ht i hi)

/-- The images of an isomorphism, for the components besides the sphere. -/
theorem exists_isoAt_of_iso (h : β.IsMarked) (h' : β'.IsMarked) (f : Iso β β') {i : β.dom.PieceIdx} (hi : i ≠ sphereIdx h) : ∃ j, j ≠ sphereIdx h' ∧ Nonempty (IsoAt (β := β) (β' := β') i j) := by
  obtain ⟨x, hx⟩ := β.exists_pieceOf i
  exact ⟨β'.dom.pieceOf (f.φ.φ x), fun h1 => hi (hx.symm.trans ((pieceOf_iso_eq_sphereIdx h h' f x).1 h1)), ⟨⟨f, (image_connSet_iff _ _ f).2 ⟨x, hx, rfl⟩⟩⟩⟩

namespace BlockCount

open scoped NNReal

variable {B : BlockCount δ par bp} {c₀ : Building H 3 (δ.δ 0).δ}

variable (B) in
/-- The blocks with `k` components, on one floor. -/
def layer (k : ℕ) : BlockCount δ par bp where
  σ β d := if β.data.top = 0 ∧ β.cls.numParts = k + 1 then B.σ β d else 0
  iso f d d' h1 h2 h3 := by rw [cls_iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt, f.top, B.iso f d d' h1 h2 h3]
  renumber α d d' h := by split_ifs; exacts [B.renumber α d d' h, (mul_zero _).symm]
  rotate α d d' x o h1 h2 h3 h4 h5 h6 := by
    by_cases h7 : α.data.top = 0 ∧ α.cls.numParts = k + 1
    · rw [if_pos h7, if_pos h7]; exact B.rotate α d d' x o h1 h2 h3 h4 h5 h6
    · rw [if_neg h7, if_neg h7, mul_zero]
  marks β d h := B.marks β d (ite_ne_right_iff.1 h).2
  even β d h := B.even β d (ite_ne_right_iff.1 h).2
  finite C := (B.finite C).subset fun z ⟨⟨d, h⟩, h'⟩ => ⟨⟨d, (ite_ne_right_iff.1 h).2⟩, h'⟩

variable (hN : H.IsNondegenerate) {K : ℝ≥0}

theorem _root_.SFT.Building.DecoWeight.PeriodBound.layer (hK : B.toDecoWeight.PeriodBound K) (k : ℕ) : (B.layer k).toDecoWeight.PeriodBound K := fun α d h => hK α d (ite_ne_right_iff.1 h).2

variable (B) in
/-- The member `x` of the series, in the completion. -/
def tm (r : ℚ) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α) (hK : B.toDecoWeight.PeriodBound K) (x : ClOne δ) : Weyl.WHat (vars hN par) K := Weyl.toHat (vars hN par) K ((B.blocks hN r dec hK).term x)

open Classical in
theorem tm_layer (r : ℚ) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α) (hK : B.toDecoWeight.PeriodBound K) (k : ℕ) (x : ClOne δ) :
    (B.layer k).tm hN r dec (hK.layer k) x = if EndsGood x.1.out ∧ x.1.out.cls.numParts = k + 1 then (r * wt x.1.out) • val hN B.toDecoWeight x.1.out (dec _) else 0 := by
  refine Weyl.WHat.ext fun m => ?_
  have e : ((B.layer k).tm hN r dec (hK.layer k) x).1 m = (if EndsGood x.1.out then r * (wt x.1.out * (if x.1.out.data.top = 0 ∧ x.1.out.cls.numParts = k + 1 then B.σ x.1.out (dec _) else 0)) else 0) * (Weyl.WHat.wd (vars hN par) K (goodWord x.1.out (dec _).N) (goodWord x.1.out (dec _).P) (hexp x.1.out) x.1.out.cls.2).1 m := rfl
  rw [e]
  by_cases h1 : EndsGood x.1.out
  · by_cases h2 : x.1.out.cls.numParts = k + 1
    · rw [if_pos h1, if_pos ⟨x.2, h2⟩, if_pos ⟨h1, h2⟩]
      change _ = (r * wt x.1.out) * (B.σ x.1.out (dec _) * _)
      ring
    · rw [if_pos h1, if_neg fun h => h2 h.2, if_neg fun h => h2 h.2, mul_zero, mul_zero, zero_mul]; rfl
  · rw [if_neg h1, if_neg fun h => h1 h.1, zero_mul]; rfl

theorem tm_layer_of_iso {r : ℚ} {dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α} (hK : B.toDecoWeight.PeriodBound K) {k : ℕ} {x : ClOne δ} (f : Iso β x.1.out) (hg : EndsGood β) (hk : β.cls.numParts = k + 1) (d : Deco bp β) :
    (B.layer k).tm hN r dec (hK.layer k) x = (r * wt β) • val hN B.toDecoWeight β d := by
  classical
  have hg' := (endsGood_iso f).2 hg
  rw [tm_layer hN r dec hK, if_pos ⟨hg', by rw [cls_iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt]; exact hk⟩, wt_congr f, val_indep hN B hg' (d.map f) (dec _), val_iso]

theorem of_tm_layer_ne {r : ℚ} {dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α} {hK : B.toDecoWeight.PeriodBound K} {k : ℕ} {x : ClOne δ} (h : (B.layer k).tm hN r dec (hK.layer k) x ≠ 0) :
    EndsGood x.1.out ∧ x.1.out.cls.numParts = k + 1 ∧ val (K := K) hN B.toDecoWeight x.1.out (dec _) ≠ 0 := by
  classical
  rw [tm_layer hN r dec hK] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := ite_ne_right_iff.1 h
  exact ⟨h1, h2, fun h4 => h3 (by rw [h4, smul_zero])⟩

theorem σ_ne_of_val_ne (hg : EndsGood β) {d : Deco bp β} (h : val (K := K) hN B.toDecoWeight β d ≠ 0) (d' : Deco bp β) : B.σ β d' ≠ 0 := fun h1 => h (by
  rw [← val_indep hN B hg d d', val, h1, zero_smul])

/-- **The pair `x = (b_i ⊔ c, b ∖ b_i ⊔ c)` belongs to `b ⊔ c`.** -/
def IsPair (x : ClOne δ) (q : ClOne δ × ClOne δ) : Prop := ∃ (γ : Building H 3 (δ.δ 0).δ) (h : γ.IsMarked) (ht : γ.data.top = 0) (i : γ.dom.PieceIdx) (hi : i ≠ sphereIdx h),
  oneCl γ ht = x ∧ compCl h ht i = q.1 ∧ restCl h ht i hi = q.2

/-- A pair can be read at every building of the class. -/
theorem IsPair.at {q : ClOne δ × ClOne δ} (h : β.IsMarked) (ht : β.data.top = 0) (hq : IsPair (oneCl β ht) q) : ∃ (i : β.dom.PieceIdx) (hi : i ≠ sphereIdx h), compCl h ht i = q.1 ∧ restCl h ht i hi = q.2 := by
  obtain ⟨γ, h', ht', i, hi, e1, e2, e3⟩ := hq
  obtain ⟨f⟩ := (oneCl_eq_iff ht').1 e1
  obtain ⟨f'⟩ := oneCl_iso β ht
  obtain ⟨j, hj, ⟨g⟩⟩ := exists_isoAt_of_iso h' h (f.trans f'.symm) hi
  obtain ⟨⟨a⟩, ⟨b⟩⟩ := g.nonempty h' ht' h ht hi hj
  refine ⟨j, hj, ?_, ?_⟩
  · exact ((oneCl_eq_iff _).2 ⟨a.symm.trans (oneCl_iso _ (top_comp h' ht' i)).some⟩ : compCl h ht j = compCl h' ht' i).trans e2
  · exact ((oneCl_eq_iff _).2 ⟨b.symm.trans (oneCl_iso _ (top_rest h' ht' i hi)).some⟩ : restCl h ht j hj = restCl h' ht' i hi).trans e3

variable (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α) (hK : B.toDecoWeight.PeriodBound K)

include dec hK in
/-- **The product for a pair.** -/
theorem IsProduct.pair_val (hp : B.IsProduct) {k : ℕ} {r : ℚ} {q : ClOne δ × ClOne δ} (h : β.IsMarked) (ht : β.data.top = 0) {i : β.dom.PieceIdx} (hi : i ≠ sphereIdx h) (e1 : compCl h ht i = q.1) (e2 : restCl h ht i hi = q.2)
    (hg : EndsGood β) (hk : β.cls.numParts = k + 1 + 1) (d : Deco bp β) :
    Weyl.WHat.nprod ((B.layer 1).tm hN r dec (hK.layer 1) q.1) ((B.layer k).tm hN r dec (hK.layer k) q.2) = ((r * wt (comp h ht i)) * (r * wt (rest h ht i hi))) • val hN B.toDecoWeight β d := by
  obtain ⟨g1, g2⟩ := (endsGood_iff_parts h ht i hi).1 hg
  obtain ⟨f1⟩ := (oneCl_eq_iff _).1 e1
  obtain ⟨f2⟩ := (oneCl_eq_iff _).1 e2
  have hs : ∀ (r : ℚ) (f g : Weyl.WHat (vars hN par) K), Weyl.WHat.nprod (r • f) g = r • Weyl.WHat.nprod f g := fun r f g => by
    rw [← Weyl.WHat.M_apply, Weyl.WHat.M_smul]; rfl
  rw [tm_layer_of_iso hN hK f1 g1 (numParts_comp h ht i hi) (dec _), tm_layer_of_iso hN hK f2 g2 (Nat.succ_injective ((numParts_rest h ht i hi).symm.trans hk)) (dec _), hs, Weyl.WHat.nprod_smul, smul_smul, hp.val_eq h ht i hi hN hg d (dec _) (dec _)]

/-- **Every pair comes from a block.** -/
theorem IsProduct.exists_isPair (hc : B.IsNormalized c₀) {l : ℝ} (hl : c₀.HasLevel l) (hp : B.IsProduct) {k : ℕ} {r : ℚ} {q : ClOne δ × ClOne δ} (h1 : (B.layer 1).tm hN r dec (hK.layer 1) q.1 ≠ 0) (h2 : (B.layer k).tm hN r dec (hK.layer k) q.2 ≠ 0) :
    ∃ (γ : Building H 3 (δ.δ 0).δ) (h : γ.IsMarked) (ht : γ.data.top = 0) (i : γ.dom.PieceIdx) (hi : i ≠ sphereIdx h), compCl h ht i = q.1 ∧ restCl h ht i hi = q.2 ∧ EndsGood γ ∧ γ.cls.numParts = k + 1 + 1 := by
  obtain ⟨g1, n1, v1⟩ := of_tm_layer_ne hN (hK := hK) h1
  obtain ⟨g2, n2, v2⟩ := of_tm_layer_ne hN (hK := hK) h2
  have s1 := σ_ne_of_val_ne hN g1 v1
  have s2 := σ_ne_of_val_ne hN g2 v2
  have m1 := hp.marked _ _ (s1 (dec _)) q.1.2
  have m2 := hp.marked _ _ (s2 (dec _)) q.2.2
  obtain ⟨e1⟩ := hp.iso_sph hc dec m1 q.1.2 s1
  obtain ⟨e2⟩ := hp.iso_sph hc dec m2 q.2.2 s2
  obtain ⟨l1, hl1⟩ := hasLevel_of_iso hc.top hl m1 q.1.2 ⟨e1⟩
  obtain ⟨l2, hl2⟩ := hasLevel_of_iso hc.top hl m2 q.2.2 ⟨e2⟩
  rw [numParts_cls, card_type_eq] at n1
  obtain ⟨i₁, hi₁, hu⟩ := (Nat.card_eq_two_iff' (sphereIdx m1)).1 n1
  obtain ⟨γ, h, ht, i, hi, -, ⟨f1⟩, ⟨f2⟩⟩ := exists_union m2 q.2.2 m1 q.1.2 hi₁ (fun j => or_iff_not_imp_right.2 fun hj => hu j hj) hl2 hl1 ⟨e2.symm.trans e1⟩
  refine ⟨γ, h, ht, i, hi, (oneCl_eq_iff _).2 ⟨f1⟩, (oneCl_eq_iff _).2 ⟨f2⟩, (endsGood_iff_parts h ht i hi).2 ⟨(endsGood_iso f1).1 g1, (endsGood_iso f2).1 g2⟩, ?_⟩
  rw [numParts_rest h ht i hi, ← cls_iso f2 le_rfl (δ.δ 0).pos (δ.δ 0).lt, n2]

include dec in
theorem IsProduct.exists_level (hc : B.IsNormalized c₀) {l : ℝ} (hl : c₀.HasLevel l) (hp : B.IsProduct) (h : β.IsMarked) (ht : β.data.top = 0) (hg : EndsGood β) {d : Deco bp β} (hv : val (K := K) hN B.toDecoWeight β d ≠ 0) : Nonempty (Iso c₀ (sph h ht)) ∧ ∃ l', β.HasLevel l' := by
  have e := hp.iso_sph hc dec h ht (σ_ne_of_val_ne hN hg hv)
  exact ⟨e, hasLevel_of_iso hc.top hl h ht e⟩

include dec in
/-- **The number of the components with a given pair**: orbit and stabilizer, with the automorphisms of the sphere. -/
theorem IsProduct.card_mul (hc : B.IsNormalized c₀) {l : ℝ} (hl : c₀.HasLevel l) (hp : B.IsProduct) (h : β.IsMarked) (ht : β.data.top = 0) (hg : EndsGood β) {d : Deco bp β} (hv : val (K := K) hN B.toDecoWeight β d ≠ 0) {i : β.dom.PieceIdx} (hi : i ≠ sphereIdx h) :
    ((wt c₀)⁻¹ * wt (comp h ht i)) * ((wt c₀)⁻¹ * wt (rest h ht i hi)) =
      Nat.card {j : {j // j ≠ sphereIdx h} // compCl h ht j.1 = compCl h ht i ∧ restCl h ht j.1 j.2 = restCl h ht i hi} * ((wt c₀)⁻¹ * wt β) := by
  obtain ⟨⟨e⟩, l', hl'⟩ := hp.exists_level hN dec hc hl h ht hg hv
  have h1 := card_orbit β i
  have h2 := card_isoAt_mul h ht h ht i i hi hi hl' hl'
  have h3 : Nat.card {j : {j // j ≠ sphereIdx h} // compCl h ht j.1 = compCl h ht i ∧ restCl h ht j.1 j.2 = restCl h ht i hi} = Nat.card {j // Nonempty (IsoAt (β := β) (β' := β) i j)} := by
    have hs : ∀ j, Nonempty (IsoAt (β := β) (β' := β) i j) → j ≠ sphereIdx h := fun j ⟨g⟩ hj => by
      obtain ⟨x, hx, hx'⟩ := (image_connSet_iff _ _ g.1).1 g.2
      exact hi (hx.symm.trans ((pieceOf_iso_eq_sphereIdx h h g.1 x).1 (hx'.trans hj)))
    have key : ∀ j (hj : j ≠ sphereIdx h), (compCl h ht j = compCl h ht i ∧ restCl h ht j hj = restCl h ht i hi) ↔ Nonempty (IsoAt (β := β) (β' := β) i j) := fun j hj => by
      constructor
      · rintro ⟨a, b⟩
        obtain ⟨a⟩ := (oneCl_eq_iff _).1 a.symm
        obtain ⟨b⟩ := (oneCl_eq_iff _).1 b.symm
        exact exists_isoAt h ht h ht i j hi hj hl' hl' (a.trans (oneCl_iso _ (top_comp h ht j)).some.symm) (b.trans (oneCl_iso _ (top_rest h ht j hj)).some.symm)
      · rintro ⟨g⟩
        obtain ⟨⟨a⟩, ⟨b⟩⟩ := g.nonempty h ht h ht hi hj
        exact ⟨(oneCl_eq_iff _).2 ⟨a.symm.trans (oneCl_iso _ (top_comp h ht i)).some⟩, (oneCl_eq_iff _).2 ⟨b.symm.trans (oneCl_iso _ (top_rest h ht i hi)).some⟩⟩
    exact Nat.card_congr ⟨fun j => ⟨j.1.1, (key _ j.1.2).1 j.2⟩, fun j => ⟨⟨j.1, hs _ j.2⟩, (key _ (hs _ j.2)).2 j.2⟩, fun _ => rfl, fun _ => rfl⟩
  have h4 : Nat.card (Iso (sph h ht) (sph h ht)) = Nat.card (Iso c₀ c₀) := by
    have := wt_congr e
    exact (Nat.cast_injective (R := ℚ) (inv_injective this)).symm
  rw [h3]
  have p0 := card_aut_pos le_rfl (δ.δ 0).pos (δ.δ 0).lt c₀
  have p1 := card_aut_pos le_rfl (δ.δ 0).pos (δ.δ 0).lt β
  have p2 := card_aut_pos le_rfl (δ.δ 0).pos (δ.δ 0).lt (comp h ht i)
  have p3 := card_aut_pos le_rfl (δ.δ 0).pos (δ.δ 0).lt (rest h ht i hi)
  rw [h4] at h2
  rw [← h1] at p1
  simp only [wt, inv_inv]
  rw [← h1]
  have p4 := Nat.pos_of_mul_pos_right p1
  have p5 := Nat.pos_of_mul_pos_left p1
  have h2' : (Nat.card (IsoAt (β := β) (β' := β) i i) : ℚ) * Nat.card (Iso c₀ c₀) = Nat.card (Iso (comp h ht i) (comp h ht i)) * Nat.card (Iso (rest h ht i hi) (rest h ht i hi)) := by exact_mod_cast h2
  push_cast
  have q0 : (Nat.card (Iso c₀ c₀) : ℚ) ≠ 0 := by positivity
  have q2 : (Nat.card (Iso (comp h ht i) (comp h ht i)) : ℚ) ≠ 0 := by positivity
  have q3 : (Nat.card (Iso (rest h ht i hi) (rest h ht i hi)) : ℚ) ≠ 0 := by positivity
  have q4 : (Nat.card (IsoAt (β := β) (β' := β) i i) : ℚ) ≠ 0 := by positivity
  have q5 : (Nat.card {j // Nonempty (IsoAt (β := β) (β' := β) i j)} : ℚ) ≠ 0 := by positivity
  field_simp
  linear_combination h2'


/-- The coefficients of the normally ordered product of two series. -/
theorem nprod_series_apply {B₁ B₂ : BlockCount δ par bp} (r : ℚ) (h₁ : B₁.toDecoWeight.PeriodBound K) (h₂ : B₂.toDecoWeight.PeriodBound K) (m : Weyl.Mon (Good H)) :
    (support fun q : ClOne δ × ClOne δ => (Weyl.WHat.nprod (B₁.tm hN r dec h₁ q.1) (B₂.tm hN r dec h₂ q.2)).1 m).Finite ∧
      (Weyl.WHat.nprod (B₁.series hN r dec h₁) (B₂.series hN r dec h₂)).1 m = ∑ᶠ q : ClOne δ × ClOne δ, (Weyl.WHat.nprod (B₁.tm hN r dec h₁ q.1) (B₂.tm hN r dec h₂ q.2)).1 m := by
  have h1 := Weyl.WHat.LocFin.toNorm (B₁.blocks hN r dec h₁).locFin
  have h2 := Weyl.WHat.LocFin.toNorm (B₂.blocks hN r dec h₂).locFin
  exact ⟨Weyl.mul_pairs_finite h1 h2 m, Weyl.csum_mul_csum_apply h1 h2 m⟩

/-- **One component is taken off**: `(k + 1) U_{k+1} = :F U_k:`, where `U_k` is the series of the blocks with `k` components and `F = U_1`. -/
theorem IsProduct.layer_succ (hc : B.IsNormalized c₀) {l : ℝ} (hl : c₀.HasLevel l) (hp : B.IsProduct) (k : ℕ) :
    ((k : ℚ) + 1) • (B.layer (k + 1)).series hN (wt c₀)⁻¹ dec (hK.layer (k + 1)) = Weyl.WHat.nprod ((B.layer 1).series hN (wt c₀)⁻¹ dec (hK.layer 1)) ((B.layer k).series hN (wt c₀)⁻¹ dec (hK.layer k)) := by
  classical
  refine Weyl.WHat.ext fun m => ?_
  obtain ⟨hS, e⟩ := nprod_series_apply hN dec (wt c₀)⁻¹ (hK.layer 1) (hK.layer k) m
  rw [e]
  set r := (wt c₀)⁻¹ with hr
  have hT : (support fun x => ((B.layer (k + 1)).tm hN r dec (hK.layer (k + 1)) x).1 m).Finite := ((B.layer (k + 1)).blocks hN r dec (hK.layer (k + 1))).locFin.fin m
  -- the coefficients which are not zero
  have hne : ∀ {q : ClOne δ × ClOne δ}, (Weyl.WHat.nprod ((B.layer 1).tm hN r dec (hK.layer 1) q.1) ((B.layer k).tm hN r dec (hK.layer k) q.2)).1 m ≠ 0 → (B.layer 1).tm hN r dec (hK.layer 1) q.1 ≠ 0 ∧ (B.layer k).tm hN r dec (hK.layer k) q.2 ≠ 0 := fun {q} h => by
    have hs0 : ∀ f : Weyl.WHat (vars hN par) K, Weyl.WHat.nprod 0 f = 0 := fun f => by rw [← Weyl.WHat.M_apply, Weyl.WHat.M_zero]; rfl
    have hs1 : ∀ f : Weyl.WHat (vars hN par) K, Weyl.WHat.nprod f 0 = 0 := fun f => by rw [← Weyl.WHat.M_apply, map_zero]
    exact ⟨fun h0 => h (by rw [h0, hs0]; rfl), fun h0 => h (by rw [h0, hs1]; rfl)⟩
  -- the block of a pair
  have hπ : ∀ q : ClOne δ × ClOne δ, ∃ x : ClOne δ, (Weyl.WHat.nprod ((B.layer 1).tm hN r dec (hK.layer 1) q.1) ((B.layer k).tm hN r dec (hK.layer k) q.2)).1 m ≠ 0 →
      ∃ (γ : Building H 3 (δ.δ 0).δ) (h : γ.IsMarked) (ht : γ.data.top = 0) (i : γ.dom.PieceIdx) (hi : i ≠ sphereIdx h), oneCl γ ht = x ∧ compCl h ht i = q.1 ∧ restCl h ht i hi = q.2 ∧ EndsGood γ ∧ γ.cls.numParts = k + 1 + 1 := fun q => by
    by_cases h : (Weyl.WHat.nprod ((B.layer 1).tm hN r dec (hK.layer 1) q.1) ((B.layer k).tm hN r dec (hK.layer k) q.2)).1 m ≠ 0
    · obtain ⟨γ, h1, ht, i, hi, a⟩ := hp.exists_isPair hN dec hK hc hl (hne h).1 (hne h).2
      exact ⟨oneCl γ ht, fun _ => ⟨γ, h1, ht, i, hi, rfl, a⟩⟩
    · exact ⟨q.1, fun h' => (h h').elim⟩
  choose π hπ using hπ
  -- a block is determined by a pair
  have huniq : ∀ {q : ClOne δ × ClOne δ} {β γ : Building H 3 (δ.δ 0).δ} (h : β.IsMarked) (ht : β.data.top = 0) (h' : γ.IsMarked) (ht' : γ.data.top = 0) {i : β.dom.PieceIdx} (hi : i ≠ sphereIdx h) {j : γ.dom.PieceIdx} (hj : j ≠ sphereIdx h'),
      compCl h ht i = q.1 → restCl h ht i hi = q.2 → compCl h' ht' j = q.1 → restCl h' ht' j hj = q.2 → (∃ l, β.HasLevel l) → (∃ l, γ.HasLevel l) → oneCl β ht = oneCl γ ht' := fun {q β γ} h ht h' ht' {i} hi {j} hj a1 a2 b1 b2 ⟨l₁, c1⟩ ⟨l₂, c2⟩ => by
    obtain ⟨f1⟩ := (oneCl_eq_iff _).1 (a1.trans b1.symm)
    obtain ⟨f2⟩ := (oneCl_eq_iff _).1 (a2.trans b2.symm)
    obtain ⟨g⟩ := exists_isoAt h ht h' ht' i j hi hj c1 c2 (f1.trans (oneCl_iso _ (top_comp h' ht' j)).some.symm) (f2.trans (oneCl_iso _ (top_rest h' ht' j hj)).some.symm)
    exact (oneCl_eq_iff _).2 ⟨g.1.trans (oneCl_iso γ ht').some⟩
  change ((k : ℚ) + 1) * ∑ᶠ x, ((B.layer (k + 1)).tm hN r dec (hK.layer (k + 1)) x).1 m = _
  refine (finsum_fibres hS hT π _ fun x s hs => ?_).symm
  -- the value at a pair
  have hval : ∀ {β : Building H 3 (δ.δ 0).δ} (h : β.IsMarked) (ht : β.data.top = 0) {i : β.dom.PieceIdx} (hi : i ≠ sphereIdx h) {q : ClOne δ × ClOne δ}, compCl h ht i = q.1 → restCl h ht i hi = q.2 → EndsGood β → β.cls.numParts = k + 1 + 1 → oneCl β ht = x →
      (Weyl.WHat.nprod ((B.layer 1).tm hN r dec (hK.layer 1) q.1) ((B.layer k).tm hN r dec (hK.layer k) q.2)).1 m = (r * wt (comp h ht i)) * (r * wt (rest h ht i hi)) * (val (K := K) hN B.toDecoWeight β (dec β)).1 m ∧
        ((B.layer (k + 1)).tm hN r dec (hK.layer (k + 1)) x).1 m = (r * wt β) * (val (K := K) hN B.toDecoWeight β (dec β)).1 m := fun {β} h ht {i} hi {q} a1 a2 hg hk hx => by
    obtain ⟨f⟩ := (oneCl_eq_iff ht).1 hx
    exact ⟨by rw [hp.pair_val hN dec hK h ht hi a1 a2 hg hk (dec β)]; rfl, by rw [tm_layer_of_iso hN hK f hg hk (dec β)]; rfl⟩
  by_cases hx : ((B.layer (k + 1)).tm hN r dec (hK.layer (k + 1)) x).1 m = 0
  · rw [hx, mul_zero]
    refine Finset.sum_eq_zero fun q hq => ?_
    obtain ⟨h1, h2⟩ := (hs q).1 hq
    obtain ⟨γ, h, ht, i, hi, e1, e2, e3, e4, e5⟩ := hπ q h1
    obtain ⟨v1, v2⟩ := hval h ht hi e2 e3 e4 e5 (e1.trans h2)
    rw [hx] at v2
    have hr0 : r ≠ 0 := inv_ne_zero (wt_pos le_rfl (δ.δ 0).pos (δ.δ 0).lt c₀).ne'
    rw [v1, ((mul_eq_zero.1 v2.symm).resolve_left (mul_ne_zero hr0 (wt_pos le_rfl (δ.δ 0).pos (δ.δ 0).lt γ).ne')), mul_zero]
  · -- the components of `x`
    have hx0 : (B.layer (k + 1)).tm hN r dec (hK.layer (k + 1)) x ≠ 0 := fun h0 => hx (by rw [h0]; rfl)
    obtain ⟨hg, hk, hv⟩ := of_tm_layer_ne hN (hK := hK) hx0
    have h := hp.marked _ _ (σ_ne_of_val_ne hN hg hv (dec _)) x.2
    have ht := x.2
    have hox : oneCl x.1.out ht = x := (oneCl_eq_iff ht).2 ⟨Iso.refl _⟩
    have hlev := (hp.exists_level hN dec hc hl h ht hg hv).2
    let I := {j : x.1.out.dom.PieceIdx // j ≠ sphereIdx h}
    let := Fintype.ofFinite I
    let p : I → ClOne δ × ClOne δ := fun j => (compCl h ht j.1, restCl h ht j.1 j.2)
    have hfib : ∀ j : I, (Weyl.WHat.nprod ((B.layer 1).tm hN r dec (hK.layer 1) (p j).1) ((B.layer k).tm hN r dec (hK.layer k) (p j).2)).1 m = (Finset.univ.filter fun j' => p j' = p j).card * ((B.layer (k + 1)).tm hN r dec (hK.layer (k + 1)) x).1 m := fun j => by
      obtain ⟨v1, v2⟩ := hval h ht j.2 (q := p j) rfl rfl hg hk hox
      have hcard : (Finset.univ.filter fun j' => p j' = p j).card = Nat.card {j' : I // compCl h ht j'.1 = compCl h ht j.1 ∧ restCl h ht j'.1 j'.2 = restCl h ht j.1 j.2} := by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        exact Nat.card_congr (Equiv.subtypeEquivRight fun j' => Prod.ext_iff)
      rw [v1, v2, hr, hp.card_mul hN dec hc hl h ht hg hv j.2, hcard, mul_assoc]
    have hs' : s = Finset.univ.image p := by
      ext q
      rw [hs, Finset.mem_image]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨γ, h', ht', i, hi, e1, e2, e3, -, -⟩ := hπ q h1
        obtain ⟨j, hj, a1, a2⟩ := IsPair.at (q := q) h ht ⟨γ, h', ht', i, hi, e1.trans (h2.trans hox.symm), e2, e3⟩
        exact ⟨⟨j, hj⟩, Finset.mem_univ _, Prod.ext a1 a2⟩
      · rintro ⟨j, -, rfl⟩
        have h1 : (Weyl.WHat.nprod ((B.layer 1).tm hN r dec (hK.layer 1) (p j).1) ((B.layer k).tm hN r dec (hK.layer k) (p j).2)).1 m ≠ 0 := by
          rw [hfib]
          exact mul_ne_zero (Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨j, by simp⟩).ne') hx
        refine ⟨h1, ?_⟩
        obtain ⟨γ, h', ht', i, hi, e1, e2, e3, e4, e5⟩ := hπ _ h1
        have hvγ : val (K := K) hN B.toDecoWeight γ (dec γ) ≠ 0 := fun h0 => h1 (by
          rw [hp.pair_val hN dec hK h' ht' hi e2 e3 e4 e5 (dec γ), h0, smul_zero]; rfl)
        exact e1.symm.trans ((huniq h' ht' h ht hi j.2 e2 e3 rfl rfl (hp.exists_level hN dec hc hl h' ht' e4 hvγ).2 hlev).trans hox)
    have hI : (Fintype.card I : ℚ) = k + 1 := by
      have h1 : Nat.card x.1.out.dom.PieceIdx = k + 1 + 1 := by rw [← card_type_eq]; exact hk
      have h2 : Nat.card I + 1 = Nat.card x.1.out.dom.PieceIdx := by
        have := Nat.card_congr (Equiv.sumCompl fun j : x.1.out.dom.PieceIdx => j = sphereIdx h)
        rw [← this, Nat.card_sum, add_comm]
        congr 1
        exact (Nat.card_unique (α := {j // j = sphereIdx h})).symm
      rw [← Nat.card_eq_fintype_card]
      have h3 : Nat.card I = k + 1 := by omega
      rw [h3]; push_cast; ring
    rw [hs', ← hI]
    have h4 : (Fintype.card I : ℚ) = ∑ q ∈ Finset.univ.image p, ((Finset.univ.filter fun j' => p j' = q).card : ℚ) := by
      rw [← Finset.card_univ, Finset.card_eq_sum_card_image p]; push_cast; rfl
    rw [h4, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    exact hfib j


/-! ## 4. The exponential -/

/-- A solution with one component is the sphere. -/
theorem IsProduct.inv_of_one (hp : B.IsProduct) {d : Deco bp β} (hσ : B.σ β d ≠ 0) (ht : β.data.top = 0) (h1 : β.cls.numParts = 1) : β.inv = sphereInv := by
  have h := hp.marked _ _ hσ ht
  rw [numParts_cls, card_type_eq, Nat.card_eq_one_iff_unique] at h1
  obtain ⟨hs, -⟩ := h1
  have hW : β.connSet (sphereIdx h) = univ := eq_univ_of_forall fun x => hs.elim _ _
  obtain ⟨f, -⟩ := exists_iso_part (isPart_connSet h ht (sphereIdx h)) hW
  exact (inv_iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt).trans (inv_sph h ht)

include dec in
/-- The constant sphere has one component. -/
theorem IsProduct.numParts_sphere (hc : B.IsNormalized c₀) (hp : B.IsProduct) : c₀.cls.numParts = 1 := by
  have h1 : ∀ d, B.σ c₀ d ≠ 0 := fun d => by rw [hc.one]; exact one_ne_zero
  have h := hp.marked _ _ (h1 (dec _)) hc.top
  obtain ⟨f⟩ := hp.iso_sph hc dec h hc.top h1
  rw [← cls_iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt, numParts_cls, card_type_eq]
  exact card_pieces_own h hc.top _

/-- **The blocks without components**: the series is `1`. -/
theorem IsProduct.layer_zero (hc : B.IsNormalized c₀) (hp : B.IsProduct) : (B.layer 0).series hN (wt c₀)⁻¹ dec (hK.layer 0) = 1 := by
  classical
  have h0 : (B.layer 0).IsNormalized c₀ := ⟨hc.top, hc.inv, fun d => (if_pos ⟨hc.top, hp.numParts_sphere dec hc⟩).trans (hc.one d), fun β d h => hc.only β d (ite_ne_right_iff.1 h).2⟩
  refine Weyl.WHat.ext fun m => ?_
  rw [Weyl.WHat.one_apply]
  by_cases hm : m = 0
  · rw [hm, if_pos rfl]; exact (B.layer 0).series_zero hN h0 dec _
  · rw [if_neg hm]
    by_contra h1
    obtain ⟨β, d, h2, h3⟩ := exists_of_series_ne _ hN _ h1
    obtain ⟨⟨h4, h5⟩, h6⟩ := ite_ne_right_iff.1 h2
    refine hm (monInv_injective ?_)
    rw [monInv_zero]
    exact add_right_cancel ((h3.symm.trans (hp.inv_of_one h6 h4 h5)).trans (zero_add _).symm)

theorem numParts_pos (β : Building H 3 (δ.δ 0).δ) : 0 < β.cls.numParts := by
  rw [numParts_cls, card_type_eq]
  obtain ⟨x, -⟩ := β.isBuilding.nontrivial 0 (Nat.zero_le _)
  exact Nat.card_pos_iff.2 ⟨⟨β.dom.pieceOf x⟩, inferInstance⟩

/-- **The series is the sum over the numbers of the components.** -/
theorem series_eq_finsum_layer (r : ℚ) (m : Weyl.Mon (Good H)) : (B.series hN r dec hK).1 m = ∑ᶠ k, ((B.layer k).series hN r dec (hK.layer k)).1 m := by
  classical
  have hS : (support fun x => (B.tm hN r dec hK x).1 m).Finite := (B.blocks hN r dec hK).locFin.fin m
  have hk : ∀ k x, ((B.layer k).tm hN r dec (hK.layer k) x).1 m = if x.1.out.cls.numParts = k + 1 then (B.tm hN r dec hK x).1 m else 0 := fun k x => by
    have e : ∀ B : BlockCount δ par bp, ∀ hK : B.toDecoWeight.PeriodBound K, (B.tm hN r dec hK x).1 m = (B.blocks hN r dec hK).c x * (Weyl.WHat.wd (vars hN par) K (goodWord x.1.out (dec _).N) (goodWord x.1.out (dec _).P) (hexp x.1.out) x.1.out.cls.2).1 m := fun _ _ => rfl
    have hc : ((B.layer k).blocks hN r dec (hK.layer k)).c x = if x.1.out.cls.numParts = k + 1 then (B.blocks hN r dec hK).c x else 0 := by
      have e2 : (B.layer k).σ x.1.out (dec _) = if x.1.out.cls.numParts = k + 1 then B.σ x.1.out (dec _) else 0 := if_congr (and_iff_right x.2) rfl rfl
      change (if EndsGood x.1.out then r * (wt x.1.out * (B.layer k).σ x.1.out (dec _)) else 0) = if _ then (if EndsGood x.1.out then r * (wt x.1.out * B.σ x.1.out (dec _)) else 0) else 0
      rw [e2]
      split_ifs <;> simp
    rw [e, e, hc]
    split_ifs <;> simp
  have hser : ∀ k, ((B.layer k).series hN r dec (hK.layer k)).1 m = ∑ᶠ x, ((B.layer k).tm hN r dec (hK.layer k) x).1 m := fun _ => rfl
  have hT : (support fun k => ((B.layer k).series hN r dec (hK.layer k)).1 m).Finite := by
    refine (hS.image fun x => x.1.out.cls.numParts - 1).subset fun k h => ?_
    rw [mem_support, hser] at h
    obtain ⟨x, hx⟩ := not_forall.1 fun h' => h (finsum_eq_zero_of_forall_eq_zero h')
    rw [hk] at hx
    obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 hx
    exact ⟨x, h2, by change _ - 1 = k; omega⟩
  refine (finsum_fibres hS hT (fun x => x.1.out.cls.numParts - 1) 1 fun k s hs => ?_).trans (one_mul _)
  rw [one_mul, hser, finsum_eq_sum_of_support_subset _ (s := s) fun x hx => ?_]
  · refine Finset.sum_congr rfl fun x hx => ?_
    have h1 : x.1.out.cls.numParts - 1 = k := ((hs x).1 hx).2
    have := numParts_pos x.1.out
    rw [hk, if_pos (by omega)]
  · rw [mem_support, hk] at hx
    obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 hx
    exact (hs x).2 ⟨h2, by change _ - 1 = k; omega⟩

/-- **The generating series of the blocks is a normally ordered exponential**: `U = :e^F:`, where `F = U_1` is the series of the blocks with one component, `F = ∑ (1/#Aut b) σ(b ⊔ c) ħ^{g(b) - 1} T^{A(b)} q^N p^P` over the connected `b` with good ends. -/
theorem IsProduct.exists_series_eq_nexp (hc : B.IsNormalized c₀) {l : ℝ} (hl : c₀.HasLevel l) (hh : B.IsHol) (hp : B.IsProduct) (hM : Weyl.Elementary (vars hN par) K (holMons δ)) :
    ∃ h : Weyl.WHat.ExpData (holMons δ) ((B.layer 1).series hN (wt c₀)⁻¹ dec (hK.layer 1)), B.series hN (wt c₀)⁻¹ dec hK = Weyl.WHat.nexp h := by
  classical
  have h : Weyl.WHat.ExpData (holMons δ) ((B.layer 1).series hN (wt c₀)⁻¹ dec (hK.layer 1)) := by
    refine ⟨hM, fun m hm => ?_, grade_series _ hN _ dec _, fun m hm => ?_⟩
    · obtain ⟨β, d, h2, h3⟩ := exists_of_series_ne _ hN _ hm
      obtain ⟨⟨h4, h5⟩, h6⟩ := ite_ne_right_iff.1 h2
      rcases hh β d h6 with h7 | ⟨t, h7, h8⟩
      · obtain ⟨f⟩ := hc.only β d h6 h7
        rw [cls_iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt, hp.numParts_sphere dec hc] at h5
        omega
      · change maxHeight δ (monInv m) ≠ 0
        rwa [add_right_cancel (h3.symm.trans h8)]
    · obtain ⟨x, h1, h2, -⟩ := ((B.layer 1).blocks hN (wt c₀)⁻¹ dec (hK.layer 1)).exists_of_sum_ne hm
      obtain ⟨-, h3⟩ := ite_ne_right_iff.1 h1
      obtain ⟨⟨-, h4⟩, -⟩ := ite_ne_right_iff.1 (right_ne_zero_of_mul (right_ne_zero_of_mul h3))
      have h5 : m.h = x.1.out.cls.1.1.sum - Multiset.card x.1.out.cls.1.1 + 1 := congrArg Weyl.Mon.h h2
      have h6 : Multiset.card x.1.out.cls.1.1 = 2 := h4
      have h7 : 0 ≤ x.1.out.cls.1.1.sum := Multiset.sum_nonneg x.1.out.genera_nonneg
      rw [h5, h6]; push_cast; linarith
  exact ⟨h, Weyl.WHat.eq_nexp_of_layers h (fun k => (B.layer k).series hN (wt c₀)⁻¹ dec (hK.layer k)) (hp.layer_zero hN dec hK hc) (hp.layer_succ hN dec hK hc hl) (series_eq_finsum_layer hN dec hK _)⟩

end BlockCount

/-! ## 5. An example -/

/-- **The invariants of the two parts of a covering.** -/
theorem IsSplit.inv_add {h : β.IsMarked} (ht : β.data.top = 0) {W₁ W₂ : Set β.dom.S} (hW : β.IsSplit h W₁ W₂) : (part hW.left).inv + (part hW.right).inv = β.inv + sphereInv := by
  have hB := β.isBuilding
  have e : ∀ {W : Set β.dom.S} (hp : β.data.IsPart W 0 0), (part hp).inv = β.data.slab W 0 0 := fun hp => BuildingData.inv_restrict hp le_rfl (δ.δ 0).pos
  have hS := β.isClopen_connSet (sphereIdx h)
  have hs : β.data.slab (β.connSet (sphereIdx h)) 0 0 = sphereInv := by rw [← e (isPart_connSet h ht _)]; exact inv_sph h ht
  have h1 : β.data.slab W₁ 0 0 = β.data.slab (W₁ \ W₂) 0 0 + β.data.slab (β.connSet (sphereIdx h)) 0 0 := by
    rw [← hW.inter, ← hB.slab_union le_rfl (δ.δ 0).pos (hW.left.clopen.diff hW.right.clopen) (hW.left.clopen.inter hW.right.clopen) (disjoint_left.2 fun x hx hx' => hx.2 hx'.2), sdiff_union_inter]
  have h2 : β.inv = β.data.slab (W₁ \ W₂) 0 0 + β.data.slab W₂ 0 0 := by
    rw [← hB.slab_union le_rfl (δ.δ 0).pos (hW.left.clopen.diff hW.right.clopen) hW.right.clopen disjoint_sdiff_left, sdiff_union_self, hW.union, ← BuildingData.slab_univ, ht]
  rw [e, e, h1, h2, hs]; abel

namespace BlockCount

/-- **The product count is multiplicative**: the condition `IsProduct` holds for the count of the constant sphere alone. -/
theorem isProduct_product {c₀ : Building H 3 (δ.δ 0).δ} (hi : c₀.inv = sphereInv) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α) : (product par bp hi).IsProduct where
  marked β d h _ := isMarked_of_inv (inv_of_product_ne hi h) le_rfl (δ.δ 0).pos
  mul β h ht W₁ W₂ hW d₁ d₂ := by
    have hB := hW.inv_add ht
    have l2 : β.inv.2.1 = (d₂.N.map (part hW.right).data.orbit ++ d₁.N.map (part hW.left).data.orbit : List (OrbitsStar H)) := by
      have h1 : (part hW.left).inv.2.1 + (part hW.right).inv.2.1 = β.inv.2.1 + 0 := congrArg (fun t => t.2.1) hB
      rw [add_zero] at h1
      rw [← h1, ← Multiset.coe_add, add_comm]
      exact congrArg₂ _ (labels_eq_coe d₂.nodupN d₂.memN _) (labels_eq_coe d₁.nodupN d₁.memN _)
    have l3 : β.inv.2.2 = (d₂.P.map (part hW.right).data.orbit ++ d₁.P.map (part hW.left).data.orbit : List (OrbitsStar H)) := by
      have h1 : (part hW.left).inv.2.2 + (part hW.right).inv.2.2 = β.inv.2.2 + 0 := congrArg (fun t => t.2.2) hB
      rw [add_zero] at h1
      rw [← h1, ← Multiset.coe_add, add_comm]
      exact congrArg₂ _ (labels_eq_coe d₂.nodupP d₂.memP _) (labels_eq_coe d₁.nodupP d₁.memP _)
    obtain ⟨d, -, e1, e2⟩ := (dec β).exists_order l2 l3
    refine ⟨d, e1, e2, ?_⟩
    -- a building with the invariant of the sphere is connected
    have hconn : ∀ {γ : Building H 3 (δ.δ 0).δ}, γ.inv = sphereInv → ∀ x y, γ.dom.pieceOf x = γ.dom.pieceOf y := fun {γ} hγ x y => by
      obtain ⟨z, -, -, hz, -⟩ := exists_sphere_of_inv hγ le_rfl (δ.δ 0).pos
      have key : ∀ x, γ.dom.pieceOf z = γ.dom.pieceOf x := fun x => by
        have h1 : IsClopen {w | γ.dom.pieceOf w = γ.dom.pieceOf z} := γ.dom.isClopen_piece _
        have h2 : connectedComponent z ⊆ {w | γ.dom.pieceOf w = γ.dom.pieceOf z} := h1.connectedComponent_subset rfl
        exact (h2 (hz.superset (mem_univ x))).symm
      exact (key x).symm.trans (key y)
    by_cases hβ : Nonempty (Iso c₀ β)
    · have h1 := hconn (inv_of_iso hi hβ)
      obtain ⟨x, hx⟩ := β.exists_pieceOf (sphereIdx h)
      have h2 : W₁ ∩ W₂ = univ := hW.inter.trans (eq_univ_of_forall fun y => (h1 y x).trans hx)
      obtain ⟨f₁, -⟩ := exists_iso_part hW.left (eq_univ_of_univ_subset (h2.superset.trans inter_subset_left))
      obtain ⟨f₂, -⟩ := exists_iso_part hW.right (eq_univ_of_univ_subset (h2.superset.trans inter_subset_right))
      have n1 : Nonempty (Iso c₀ (part hW.left)) := ⟨hβ.some.trans f₁.symm⟩
      rw [product_σ_of hi hβ, product_σ_of hi n1, product_σ_of hi ⟨hβ.some.trans f₂.symm⟩, faceSign_empty, (deco_eq_nil (inv_of_iso hi n1) d₁).2]
      simp
    · rw [product_σ_of_not hi hβ]
      by_cases n1 : Nonempty (Iso c₀ (part hW.left))
      · by_cases n2 : Nonempty (Iso c₀ (part hW.right))
        · refine (hβ ?_).elim
          have key : ∀ {W : Set β.dom.S} (hp : β.data.IsPart W 0 0), Nonempty (Iso c₀ (part hp)) → β.connSet (sphereIdx h) ⊆ W → W ⊆ β.connSet (sphereIdx h) := fun {W} hp n hs x hx => by
            obtain ⟨y, hy⟩ := β.exists_pieceOf (sphereIdx h)
            have hr : range (partIncl hp) = W := β.dom.range_incl hp.clopen
            obtain ⟨x, rfl⟩ := hr.superset hx
            obtain ⟨y, rfl⟩ := hr.superset (hs hy)
            exact ((pieceOf_agree_iff (agree_part hp) ht x y).2 (hconn (inv_of_iso hi n) x y)).trans hy
          have s1 := key hW.left n1 (hW.inter.superset.trans inter_subset_left)
          have s2 := key hW.right n2 (hW.inter.superset.trans inter_subset_right)
          have hu : W₁ = univ := eq_univ_of_univ_subset ((hW.union.superset.trans (union_subset s1 s2)).trans (hW.inter.superset.trans inter_subset_left))
          obtain ⟨f₁, -⟩ := exists_iso_part hW.left hu
          exact ⟨n1.some.trans f₁⟩
        · rw [product_σ_of_not hi n2, mul_zero]
      · rw [product_σ_of_not hi n1, mul_zero, zero_mul]

/-- **All hypotheses of the theorem hold in an example**, for every `H`: the constant sphere and the count of this sphere alone. -/
theorem exists_isProduct (hbp : IsBase H bp) (q₀ : Q) : ∃ (c₀ : Building H 3 (δ.δ 0).δ) (B : BlockCount δ par bp), B.IsNormalized c₀ ∧ c₀.HasLevel 0 ∧ B.IsHol ∧ B.IsProduct := by
  have : Infinite S2 := Infinite.of_injective zetaS.symm fun z w h => by
    simpa only [zetaS_symm_apply] using congrArg zetaS h
  obtain ⟨P, hP⟩ := Infinite.exists_subset_card_eq S2 3
  have hP' : (P : Set S2).ncard = 3 := by rw [ncard_coe_finset, hP]
  have hi := inv_constSphere (H := H) (δ' := (δ.δ 0).δ) q₀ hP'
  have hm : (constSphere (H := H) q₀ hP' (δ.δ 0).δ).data.sphereMark.Nonempty := nonempty_of_ncard_ne_zero (by rw [(isMarked_of_inv hi le_rfl (δ.δ 0).pos).marks]; norm_num)
  exact ⟨_, product par bp hi, isNormalized_product hi rfl, ⟨hm, fun _ _ => rfl⟩, isHol_product hi, isProduct_product hi fun α => (Deco.exists_deco le_rfl (δ.δ 0).pos (δ.δ 0).lt hbp α).some⟩

end BlockCount

end Layer

end Building

end SFT
