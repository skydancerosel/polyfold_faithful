import SFT.Examples.PantsUnique
import SFT.Examples.MappingTorusUnstable

/-!
# A Hamiltonian which is not zero

`Q` is the mapping torus of `B = (1 1; 3 4)` with its stable Hamiltonian structure, and `P₀`, `P₁`, `P₂` are the simple periodic orbits through `(0, 0)`, `(1/3, 0)`, `(2/21, 1/7)`, of the periods `1, 1, 2`. The Hamiltonian is that of Eliashberg–Givental–Hofer, *Introduction to symplectic field theory* (arXiv math/0010059), section 2.2.3, for the perturbations of Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147).

* `pantsMon`: the monomial `ħ⁻¹ q_{P₀} q_{P₁} p_{P₂} T^{1/21}`.
* **`hamiltonian_pantsMon`**: for every compatible `J` of an `EigenBasis`, every weight sequence, every representative of `∂̄_J̃`, all frames and every perturbation which comes from the induction over the classes, the coefficient of the Hamiltonian at `pantsMon` is `1` or `-1`.
* **`hamiltonian_ne_zero`**: so the Hamiltonian is not zero.
* `exists_hamiltonian_ne_zero`: the data in these theorems exist.

The proof has four parts: there is a holomorphic sphere with three ends in the class (`exists_pantsBuilding_mat1134`), it is the only one up to isomorphism (`nonempty_iso_pants`), it has no automorphisms (`IsThreePointSphere.wt_eq_one`), and unstable components have area at least `1` (`EigenBasis.unstableAreaGE_one`), so that the class is not changed by the perturbation.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.longLine false

open Set Function
open scoped Manifold ContDiff MatrixGroups
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15

noncomputable section

namespace SFT

open Pants hiding dt pt
open MappingTorus Building ChartData NodedSurface EigenBasis.PantsLift SFT.Perturbation SFT.Orientation StrongPolyfoldBundle Polyfold.SBLocalization

local notation "pt" => Pants.pt

/-- The good orbit of an orbit: all orbits of the mapping torus are good. -/
def EigenBasis.good {A : SL(2, ℤ)} (e : EigenBasis A) (P : orbits (mappingTorusSH A)) : Good (mappingTorusSH A) := ⟨P, e.not_isBad P.2⟩

variable (e : EigenBasis mat1134) {P₀ P₁ P₂ : orbits (mappingTorusSH mat1134)}

/-- **The monomial** `ħ⁻¹ q_{P₀} q_{P₁} p_{P₂} T^{1/21}`. -/
def pantsMon (P₀ P₁ P₂ : orbits (mappingTorusSH mat1134)) : Weyl.Mon (Good (mappingTorusSH mat1134)) :=
  ⟨Finsupp.single (e.good P₀) 1 + Finsupp.single (e.good P₁) 1, Finsupp.single (e.good P₂) 1, -1, 1 / 21⟩

theorem monInv_pantsMon : monInv (pantsMon e P₀ P₁ P₂) = (pantsClass P₀ P₁ P₂).inv := by
  have h1 : ends (pantsMon e P₀ P₁ P₂).q = ({some P₀, some P₁} : Multiset (OrbitsStar (mappingTorusSH mat1134))) := by
    rw [pantsMon, map_add, ends_single, ends_single, one_nsmul, one_nsmul]; rfl
  have h2 : ends (pantsMon e P₀ P₁ P₂).p = ({some P₂} : Multiset (OrbitsStar (mappingTorusSH mat1134))) := by
    rw [pantsMon, ends_single, one_nsmul]; rfl
  have h3 : -(pantsMon e P₀ P₁ P₂).nu = (pantsClass P₀ P₁ P₂).inv.1.2.1 := by
    rw [euler_of_mem_threeEnds pantsClass_mem, Weyl.Mon.nu, ← card_ends, ← card_ends, h1, h2]; rfl
  exact Prod.ext (Prod.ext rfl (Prod.ext h3 rfl)) (Prod.ext h1 h2)

theorem labels_pair {S L : Type*} {a b : S} (h : a ≠ b) (f : S → L) : labels {a, b} f = {f a, f b} :=
  labels_eq_coe (l := [a, b]) (by simpa using h) (fun x => by simp) f

/-- **The class contains a holomorphic building.** -/
theorem exists_pants_cls (δ : WeightSequence e.mappingTorusJ) (h₀ : IsLineOrbit P₀ 1 0 0) (h₁ : IsLineOrbit P₁ 1 (1 / 3) 0) (h₂ : IsLineOrbit P₂ 2 (2 / 21) (1 / 7)) :
    ∃ α : Building (mappingTorusSH mat1134) 3 (δ.δ 0).δ, α.IsHolomorphic ∧ α.cls = pantsClass P₀ P₁ P₂ := by
  obtain ⟨L, O, h, hA, -, rfl, rfl, rfl, -, a1, a2, a3⟩ := exists_pantsBuilding_mat1134 e δ h₀ h₁ h₂
  refine ⟨building O h hA, a1, ?_⟩
  set α := building O h hA with hα
  have hun : ∀ x : α.dom.S, connectedComponent x = univ := component_univ
  have hcon : ConnectedSpace α.dom.S := a2.conn
  have hc : α.cls.IsConn := isConn_of_pieceOf_eq α (pt 0) fun x => PreconnectedSpace.constant inferInstance (continuous_pieceOf (X := α.dom))
  obtain ⟨g, hg⟩ := Multiset.card_eq_one.1 hc
  have b1 : labels α.data.neg α.data.orbit = {some O.P₀, some O.P₁} := by
    refine (labels_pair pt01.symm O.at_).trans ?_
    rw [O.at_zero, O.at_one]
  have b2 : labels α.data.pos α.data.orbit = {some O.P₂} := by
    refine (labels_singleton inft O.at_).trans ?_
    rw [O.at_inft]
  have b3 : α.inv.1.2.1 = -1 := by
    change α.dom.nodalEuler univ - (((α.data.neg ∪ α.data.pos) ∩ univ).ncard : ℤ) = -1
    rw [a2.euler, inter_univ, union_comm, show (α.data.pos ∪ α.data.neg : Set α.dom.S).ncard = 3 from (congrArg ncard punct_eq_union).trans ncard_punct]
    norm_num
  have b4 := α.euler_eq
  have b5 : α.type.1 = {g} := hg
  have b6 : α.type.2.2.1 = {some O.P₀, some O.P₁} := b1
  have b7 : α.type.2.2.2 = {some O.P₂} := b2
  have b8 : g = 0 := by
    rw [b3, b5, b6, b7, Multiset.map_singleton, Multiset.sum_singleton, Multiset.card_singleton, show Multiset.card ({some O.P₀, some O.P₁} : Multiset (OrbitsStar (mappingTorusSH mat1134))) = 2 from rfl] at b4
    push_cast at b4
    omega
  have b9 : α.inv.1.1 = 1 / 21 := by
    rw [← a3 (pt 0)]
    exact (congrArg α.data.partArea (hun (pt 0))).symm
  exact Prod.ext (Prod.ext (b5.trans (by rw [b8]; rfl)) (Prod.ext (ncard_empty dom.S) (Prod.ext b6 b7))) b9

set_option maxHeartbeats 1000000 in
/-- **The coefficient is `1` or `-1`.** Let `P₀`, `P₁`, `P₂` be the orbits through `(0, 0)`, `(1/3, 0)`, `(2/21, 1/7)` in the mapping torus of `(1 1; 3 4)`. For every weight sequence `δ`, every representative `R` of `∂̄_J̃`, all frames `𝔉` and every perturbation `𝒟` which comes from the induction over the classes, the coefficient of the Hamiltonian at `ħ⁻¹ q_{P₀} q_{P₁} p_{P₂} T^{1/21}` is `1` or `-1`. The signs `S` are those of the orientations `repOr`, as in `exists_hamiltonian_mul_self_eq_zero`. -/
theorem hamiltonian_pantsMon (h₀ : IsLineOrbit P₀ 1 0 0) (h₁ : IsLineOrbit P₁ 1 (1 / 3) 0) (h₂ : IsLineOrbit P₂ 2 (2 / 21) (1 / 7))
    {δ : WeightSequence e.mappingTorusJ} (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)
    (𝒟 : BClass (mappingTorusSH mat1134) → ClassData δ) (h : PerturbationData R 𝒟) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) (dec : ∀ α : Building (mappingTorusSH mat1134) 3 (δ.δ 0).δ, Deco 𝔉.basePoint α)
    (S : CountSigns R (unionU 𝒟) (unionΛ 𝒟) (czParity e.mappingTorusJ) 𝔉.basePoint) (hS : S.sgn = signOf (repOr le_rfl hR 𝔉)) :
    (S.hamiltonian (h.consistent le_rfl hR) le_rfl hR (moduliCompact le_rfl δ) e.isNondegenerate dec).1 (pantsMon e P₀ P₁ P₂) = 1 ∨
      (S.hamiltonian (h.consistent le_rfl hR) le_rfl hR (moduliCompact le_rfl δ) e.isNondegenerate dec).1 (pantsMon e P₀ P₁ P₂) = -1 := by
  have hC := e.unstableAreaGE_one δ
  obtain ⟨α, hα, cα⟩ := exists_pants_cls e δ h₀ h₁ h₂
  have h01 := h₀.ne_third h₁
  have ha : α.cls ∈ threeEnds (mappingTorusSH mat1134) := cα ▸ pantsClass_mem
  have hw : wt α = 1 := (isThreePointSphere_of_mem_threeEnds hC hα ha).1.wt_eq_one (congrArg (fun t => t.1.2.2.1) cα) (congrArg (fun t => t.1.2.2.2) cα) h01
  have hi : α.inv = (pantsClass P₀ P₁ P₂).inv := α.inv_cls.symm.trans (congrArg _ cα)
  have hN : α.inv.2.1.Nodup := by
    rw [hi]; exact Multiset.nodup_cons.2 ⟨fun h => h01 (Option.some.inj (Multiset.mem_singleton.1 h)), Multiset.nodup_singleton _⟩
  have hP : α.inv.2.2.Nodup := by rw [hi]; exact Multiset.nodup_singleton _
  have := e.hamiltonian_apply_eq_or hC R hR 𝒟 h 𝔉 dec S hS hα ha hN hP (fun β hβ cβ => nonempty_iso_pants hC h₀ h₁ h₂ hα hβ cα (cβ.trans cα)) ((monInv_pantsMon e).trans hi.symm)
  rw [hw] at this
  exact this

/-- **The Hamiltonian is not zero**, for every weight sequence, every representative of `∂̄_J̃`, all frames and every perturbation which comes from the induction. -/
theorem hamiltonian_ne_zero {δ : WeightSequence e.mappingTorusJ} (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)
    (𝒟 : BClass (mappingTorusSH mat1134) → ClassData δ) (h : PerturbationData R 𝒟) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) (dec : ∀ α : Building (mappingTorusSH mat1134) 3 (δ.δ 0).δ, Deco 𝔉.basePoint α)
    (S : CountSigns R (unionU 𝒟) (unionΛ 𝒟) (czParity e.mappingTorusJ) 𝔉.basePoint) (hS : S.sgn = signOf (repOr le_rfl hR 𝔉)) :
    S.hamiltonian (h.consistent le_rfl hR) le_rfl hR (moduliCompact le_rfl δ) e.isNondegenerate dec ≠ 0 := fun h0 => by
  obtain ⟨⟨P₀, h₀, -⟩, ⟨P₁, h₁, -⟩, ⟨P₂, h₂, -⟩, -⟩ := lineOrbits_mat1134
  have := hamiltonian_pantsMon e h₀ h₁ h₂ R hR 𝒟 h 𝔉 dec S hS
  rw [h0] at this
  rcases this with h | h
  · exact zero_ne_one h
  · exact zero_ne_one (neg_eq_zero.1 h.symm).symm

set_option maxHeartbeats 1000000 in
/-- **There is a stable Hamiltonian structure on a closed manifold of dimension `3` and a Hamiltonian `H ≠ 0` with `H H = 0`**, for each weight sequence. The data `R`, `𝒟`, `𝔉`, `dec`, `S` exist, so the theorems above are not empty. -/
theorem exists_hamiltonian_ne_zero (δ : WeightSequence e.mappingTorusJ) :
    ∃ (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (𝒟 : BClass (mappingTorusSH mat1134) → ClassData δ) (h : PerturbationData R 𝒟) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0))
      (dec : ∀ α : Building (mappingTorusSH mat1134) 3 (δ.δ 0).δ, Deco 𝔉.basePoint α) (S : CountSigns R (unionU 𝒟) (unionΛ 𝒟) (czParity e.mappingTorusJ) 𝔉.basePoint), S.sgn = signOf (repOr le_rfl hR 𝔉) ∧
      S.hamiltonian (h.consistent le_rfl hR) le_rfl hR (moduliCompact le_rfl δ) e.isNondegenerate dec ≠ 0 ∧
      S.hamiltonian (h.consistent le_rfl hR) le_rfl hR (moduliCompact le_rfl δ) e.isNondegenerate dec * S.hamiltonian (h.consistent le_rfl hR) le_rfl hR (moduliCompact le_rfl δ) e.isNondegenerate dec = 0 := by
  obtain ⟨R, hR, 𝒟, 𝔉, h, ⟨dec⟩⟩ := exists_homologyData le_rfl δ
  obtain ⟨S, hS, h2⟩ := (h.consistent le_rfl hR).exists_countSigns_hamiltonian_mul_self_eq_zero le_rfl hR e.isNondegenerate 𝔉 dec
  exact ⟨R, hR, 𝒟, h, 𝔉, dec, S, hS, hamiltonian_ne_zero e R hR 𝒟 h 𝔉 dec S hS, h2⟩

end SFT

run_cmd
  for n in ["hamiltonian_pantsMon", "hamiltonian_ne_zero", "exists_hamiltonian_ne_zero"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
