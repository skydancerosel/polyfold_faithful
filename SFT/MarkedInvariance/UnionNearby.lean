import SFT.MarkedInvariance.UnionBranchesStatement
import SFT.MarkedInvariance.UnionSetupFrames
import SFT.MarkedInvariance.SphereSplit
import SFT.Marked.BranchTransport

/-!
# The weighted oriented branches at all solutions near a union

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8, 2.3; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1, 17 and 18.3.

* `IsUnionBranches.of_mor`: the statement on the branches is carried along morphisms at the three parts.
* `UnionCuts.HasFrameSign`: the sign rule for frames of the kernels, for given compatible charts.
* `UnionCuts.isUnionBranches_centre`: the branches at the centre of the cut maps.
* **`hasUnionBranches`**: the branches at all solutions near `x`, through the same cut maps, from the sign rule.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Module
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.Linearization15 Polyfold.MPolyfold
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

universe u

namespace SFT

open NodedSurface Building ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0}

/-! ## 1. Morphisms at the parts -/

section Transport

variable {A : SEP.{u}} {f : A.Obj → A.W}

/-- **The sign of a frame of a kernel is carried along a morphism.** -/
theorem frameSign_conjOp (hF : A.E.IsScFredholmSectionFunctor f) (hsec : A.B.HasScPlusSectionsThrough) (φ : A.Mor) (hφ : φ ∈ A.X.PMor.levelSet 1) {y y' : A.X.PObj.Level 1} (hy' : A.X.PObj.levelVal 1 y' = A.X.src φ) (hy : A.X.PObj.levelVal 1 y = A.X.tgt φ)
    {hs' : A.X.PObj.levelVal 1 y' ∈ A.X.PObj.smoothSet} {hs : A.X.PObj.levelVal 1 y ∈ A.X.PObj.smoothSet} (o : Orx f hF.2 (A.X.PObj.levelVal 1 y') hs') (K : A.X.PObj.tangentFiber y' →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 y'}) {m : ℕ} (a : Fin m → A.X.PObj.tangentFiber y') :
    frameSign (linOr hF.2 hs (A.E.orMor hF hsec φ hy'.symm hy.symm hs' hs o) (conjOp φ hφ hy' hy K)) (fun i => (A.X.tangentMorCLE hφ hy' hy (a i)).1) = frameSign (linOr hF.2 hs' o K) fun i => (a i).1 := by
  rw [linOr_conjOp hF hsec φ hφ hy' hy hs' hs]
  have h2 : (fun i => (A.X.tangentMorCLE hφ hy' hy (a i)).1) = A.X.tangentMor φ ∘ fun i => (a i).1 := funext fun i => A.X.tangentMorCLE_apply hφ hy' hy (a i)
  rw [h2]
  refine frameSign_push (injOn_tangentMor φ hφ hy' hy) (fun v hv i => ?_) fun i => ⟨_, mem_univ _, rfl⟩
  have h3 := mem_fiber_of_mem_frames hF.2 hsec hs' o K rfl v hv i
  rcases isOrientedAt_linOr hF.2 hs' hsec o K with h | h
  · exact ⟨⟨v i, A.X.PObj.levelVal_injective 1 (h.1 _ h3)⟩, mem_univ _, rfl⟩
  · exact ((show ∀ w ∈ (linOr hF.2 hs' o K).frames, False by rw [h]; exact fun w hw => notMem_empty w hw) v hv).elim

open Classical in
/-- The operators of the linearization at a point in general position are read in every chart point, and they are onto. -/
theorem exists_reads_point {Λ : A.W → ℚ≥0} (hF : A.E.IsScFredholmSectionFunctor f) (hsec : A.B.HasScPlusSectionsThrough) {x : A.X.PObj.Level 1} (hK : Nonempty (KernelBranching A f Λ (A.X.PObj.levelVal 1 x))) (hx : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (hr : IsReducedOntoAtPt f Λ x)
    (p : ChartPoint A.B (A.X.PObj.levelVal 1 x)) {L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}} (hL : L ∈ (linearization f Λ x).support) : (∃ S ∈ p.linSet f, Polyfold.SBLocalization.Reads p L S) ∧ Surjective L := by
  obtain ⟨K⟩ := hK
  obtain ⟨q, S, hS, hLS⟩ := exists_reads_of_mem_support hF hsec K K.mem_U hx hL
  have h1 := q.conj_mem_linSet p hF.2 hx hS
  have h2 := Polyfold.SBLocalization.Reads.transfer (p' := p) rfl hLS
  exact ⟨⟨_, h1, h2⟩, surjective_of_reduced (hr L hL)⟩

/-- The operators of the linearization are carried along morphisms. -/
theorem conjOp_mem_support (hF : A.E.IsScFredholmSectionFunctor f) {Λ : A.W → ℚ≥0} (hΛ : IsWFunctor A Λ) (φ : A.Mor) (hφ : φ ∈ A.X.PMor.levelSet 1) {y y' : A.X.PObj.Level 1} (hy' : A.X.PObj.levelVal 1 y' = A.X.src φ) (hy : A.X.PObj.levelVal 1 y = A.X.tgt φ) (d : Nonempty (LocalLinData A Λ y'))
    {K : A.X.PObj.tangentFiber y' →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 y'}} (hK : K ∈ (linearization f Λ y').support) : conjOp φ hφ hy' hy K ∈ (linearization f Λ y).support := by
  classical
  have l : linearization f Λ y = Finsupp.mapDomain (conjOp φ hφ hy' hy) (linearization f Λ y') := linearization_functor_of_rep hF hΛ φ d hy' hy
  rw [Finsupp.mem_support_iff, l, Finsupp.mapDomain_apply (conjOp_injective_mor φ hφ hy' hy)]
  exact Finsupp.mem_support_iff.1 hK

set_option maxHeartbeats 1600000 in
-- the statement has three families of operators
/-- **The branches at a union, if the objects at the parts are replaced along morphisms.** -/
theorem IsUnionBranches.of_mor (hF : A.E.IsScFredholmSectionFunctor f) (hsec : A.B.HasScPlusSectionsThrough) {Λ : A.W → ℚ≥0} (hΛ : IsWFunctor A Λ) {x : A.X.PObj.Level 1} {xb xb' : Fin 3 → A.X.PObj.Level 1} {φ : Fin 3 → A.Mor} (hφ : ∀ b, φ b ∈ A.X.PMor.levelSet 1)
    (h' : ∀ b, A.X.PObj.levelVal 1 (xb' b) = A.X.src (φ b)) (h : ∀ b, A.X.PObj.levelVal 1 (xb b) = A.X.tgt (φ b)) (d : ∀ b, Nonempty (LocalLinData A Λ (xb' b)))
    {τ : ∀ b, A.X.PObj.tangentFiber x →ₗ[ℝ] A.X.PObj.tangentFiber (xb b)} {τ' : ∀ b, A.X.PObj.tangentFiber x →ₗ[ℝ] A.X.PObj.tangentFiber (xb' b)} (hτ : ∀ b α, τ b α = A.X.tangentMorCLE (hφ b) (h' b) (h b) (τ' b α))
    {hx : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet} {hxb' : ∀ b, A.X.PObj.levelVal 1 (xb' b) ∈ A.X.PObj.smoothSet} {hxb : ∀ b, A.X.PObj.levelVal 1 (xb b) ∈ A.X.PObj.smoothSet} {o : Orx f hF.2 (A.X.PObj.levelVal 1 x) hx} {ob' : ∀ b, Orx f hF.2 (A.X.PObj.levelVal 1 (xb' b)) (hxb' b)} {s : ℚ}
    (H : IsUnionBranches hF.2 Λ τ' o ob' s) : IsUnionBranches hF.2 Λ τ o (fun b => A.E.orMor hF hsec (φ b) (h' b).symm (h b).symm (hxb' b) (hxb b) (ob' b)) s := by
  classical
  obtain ⟨h0, κ, h1, h2⟩ := H
  have hz : ∀ b α, τ b α = 0 ↔ τ' b α = 0 := fun b α => by rw [hτ]; exact (A.X.tangentMorCLE (hφ b) (h' b) (h b)).map_eq_zero_iff
  have l : ∀ b, linearization f Λ (xb b) = Finsupp.mapDomain (conjOp (φ b) (hφ b) (h' b) (h b)) (linearization f Λ (xb' b)) := fun b => linearization_functor_of_rep hF hΛ (φ b) (d b) (h' b) (h b)
  have i := fun b => conjOp_injective_mor (φ b) (hφ b) (h' b) (h b)
  have hli : ∀ (b : Fin 3) {r t : ℕ} (a : Fin r → A.X.PObj.tangentFiber x) (c : Fin t → A.X.PObj.tangentFiber x), (Fin.append (fun i => τ b (a i)) fun i => τ b (c i)) = A.X.tangentMorCLE (hφ b) (h' b) (h b) ∘ Fin.append (fun i => τ' b (a i)) fun i => τ' b (c i) := fun b r t a c =>
    funext fun j => Fin.addCases (fun j => by rw [comp_apply, Fin.append_left, Fin.append_left, hτ]) (fun j => by rw [comp_apply, Fin.append_right, Fin.append_right, hτ]) j
  have hind : ∀ (b : Fin 3) {r : ℕ} (v : Fin r → A.X.PObj.tangentFiber (xb' b)), LinearIndependent ℝ (A.X.tangentMorCLE (hφ b) (h' b) (h b) ∘ v) → LinearIndependent ℝ v := fun b r v hv =>
    LinearIndependent.of_comp (A.X.tangentMorCLE (hφ b) (h' b) (h b)).toLinearEquiv.toLinearMap hv
  have hdim : ∀ b K, finrank ℝ (LinearMap.ker (conjOp (φ b) (hφ b) (h' b) (h b) K)) = finrank ℝ (LinearMap.ker K) := fun b K => by rw [ker_conjOp]; exact LinearEquiv.finrank_map_eq _ _
  refine ⟨fun α a0 a1 => h0 α ((hz 0 α).1 a0) ((hz 1 α).1 a1), fun L b => conjOp (φ b) (hφ b) (h' b) (h b) (κ L b), fun L hL => ?_, fun K hK => ?_⟩
  · obtain ⟨a1, a2, a3⟩ := h1 L hL
    refine ⟨fun b => ?_, fun α hα b => ?_, fun {m q p} a b c ha hb hc hb0 hc0 i0 i1 i2 e e0 e1 e2 => ?_⟩
    · rw [Finsupp.mem_support_iff, l b, Finsupp.mapDomain_apply (i b)]; exact Finsupp.mem_support_iff.1 (a1 b)
    · rw [hτ b α]; exact (mem_ker_conjOp (φ b) (hφ b) (h' b) (h b)).2 (a2 α hα b)
    · rw [hdim] at e0 e1 e2
      have k0 := hli 0 a c
      have k1 := hli 1 a b
      have k2 : (fun i => τ 2 (a i)) = A.X.tangentMorCLE (hφ 2) (h' 2) (h 2) ∘ fun i => τ' 2 (a i) := funext fun j => hτ 2 (a j)
      have := a3 a b c ha hb hc (fun j => ⟨(hz 0 _).1 (hb0 j).1, (hz 2 _).1 (hb0 j).2⟩) (fun j => ⟨(hz 1 _).1 (hc0 j).1, (hz 2 _).1 (hc0 j).2⟩) (hind 0 _ (k0 ▸ i0)) (hind 1 _ (k1 ▸ i1)) (hind 2 _ (k2 ▸ i2)) e e0 e1 e2
      rw [this, ← frameSign_conjOp hF hsec (φ 0) (hφ 0) (h' 0) (h 0) (hs := hxb 0), ← frameSign_conjOp hF hsec (φ 1) (hφ 1) (h' 1) (h 1) (hs := hxb 1), ← frameSign_conjOp hF hsec (φ 2) (hφ 2) (h' 2) (h 2) (hs := hxb 2)]
      refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg (s * ·) (congrArg _ (funext fun j => ?_))) (congrArg _ (funext fun j => ?_))) (congrArg _ (funext fun j => ?_))
      · exact congrArg Subtype.val (congrFun k0 j).symm
      · exact congrArg Subtype.val (congrFun k1 j).symm
      · exact congrArg Subtype.val (congrFun k2 j).symm
  · have h3 : ∀ b, ∃ K' ∈ (linearization f Λ (xb' b)).support, conjOp (φ b) (hφ b) (h' b) (h b) K' = K b := fun b => Finset.mem_image.1 (Finsupp.mapDomain_support (l b ▸ hK b))
    choose K' hK' e using h3
    have h4 : ∀ b, linearization f Λ (xb b) (K b) = linearization f Λ (xb' b) (K' b) := fun b => by rw [← e b, l b, Finsupp.mapDomain_apply (i b)]
    rw [Finset.prod_congr rfl fun b _ => h4 b, ← h2 K' hK']
    refine Finset.sum_congr rfl fun L _ => if_congr ?_ rfl rfl
    rw [funext_iff, funext_iff]
    exact forall_congr' fun b => by rw [← e b]; exact (i b).eq_iff

end Transport

/-! ## 2. The branches at the centre -/

section Centre

variable (h : PerturbationOver R 𝒰 Λ) (hP : UnionPerturbation 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)

/-- **The sign rule for frames of the kernels**, for the compatible charts of the cut maps: `sign(a, b, c) = (-1)^{|N₂||P₁|} sign(a₀, c₀) sign(a₁, b₁) sign(a₂)` for all operators which restrict to each other and are onto, for given decorations of the parts. -/
def UnionCuts.HasFrameSignAt {α : Building H 3 (δ.δ 0).δ} {h : α.IsMarked} {W₁ W₂ : Set α.dom.S} {hW : α.IsSplit h W₁ W₂} {x : R.S.A.X.PObj.Level 1} (C : UnionCuts R hW x) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {hF : R.S.A.E.IsScFredholmSectionFunctor R.F}
    {bp : orbits H → Q} (par : orbits H → ZMod 2) (o : DecoOrientation hF bp)
    (d₁ : Deco bp (Building.part hW.left)) (d₂ : Deco bp (Building.part hW.right)) (dc : Deco bp (Building.part (hW.isPart_inter C.top))) : Prop :=
    ∃ (f₁ : Building.Iso (Building.part hW.left) ((C.F.Tb 0).bld (R.S.A.X.PObj.levelVal 1 (C.F.xb 0)))) (f₂ : Building.Iso (Building.part hW.right) ((C.F.Tb 1).bld (R.S.A.X.PObj.levelVal 1 (C.F.xb 1)))) (fc : Building.Iso (Building.part (hW.isPart_inter C.top)) ((C.F.Tb 2).bld (R.S.A.X.PObj.levelVal 1 (C.F.xb 2))))
      (e : Deco bp (C.F.T.bld (R.S.A.X.PObj.levelVal 1 x))), e.N.map (C.F.T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = d₂.N.map (Building.part hW.right).data.orbit ++ d₁.N.map (Building.part hW.left).data.orbit ∧
        e.P.map (C.F.T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = d₂.P.map (Building.part hW.right).data.orbit ++ d₁.P.map (Building.part hW.left).data.orbit ∧
          ∀ (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (C.F.xb b) ∈ R.S.A.X.PObj.smoothSet) (L : Op R x) (Lb : ∀ b, Op R (C.F.xb b)), C.germ.Related L Lb →
            (∃ S ∈ ((UnionSetup.partGerm C.G hR hF.1.1.1).point hys).linSet R.F, Polyfold.SBLocalization.Reads ((UnionSetup.partGerm C.G hR hF.1.1.1).point hys) L S) → (∀ b, ∃ S ∈ ((UnionSetup.partGerm C.G hR hF.1.1.1).pointb hyb b).linSet R.F, Polyfold.SBLocalization.Reads ((UnionSetup.partGerm C.G hR hF.1.1.1).pointb hyb b) (Lb b) S) →
              Surjective L → (∀ b, Surjective (Lb b)) → ∀ {m q p : ℕ} {a : Fin m → R.S.A.X.PObj.tangentFiber x} {b : Fin q → R.S.A.X.PObj.tangentFiber x} {c : Fin p → R.S.A.X.PObj.tangentFiber x} {a' : ∀ k, Fin m → R.S.A.X.PObj.tangentFiber (C.F.xb k)}
                {b₁ : Fin q → R.S.A.X.PObj.tangentFiber (C.F.xb 1)} {c₀ : Fin p → R.S.A.X.PObj.tangentFiber (C.F.xb 0)}, UnionFrames C.germ L Lb a b c a' b₁ c₀ →
                decoFrameSign o x C.F.T e L (Fin.append (Fin.append a b) c) = faceSign (emptyMatching _ _) d₁ d₂ par * decoFrameSign o (C.F.xb 0) (C.F.Tb 0) (d₁.map f₁) (Lb 0) (Fin.append (a' 0) c₀) *
                  decoFrameSign o (C.F.xb 1) (C.F.Tb 1) (d₂.map f₂) (Lb 1) (Fin.append (a' 1) b₁) * decoFrameSign o (C.F.xb 2) (C.F.Tb 2) (dc.map fc) (Lb 2) (a' 2)

/-- The sign rule for all decorations of the parts. -/
def UnionCuts.HasFrameSign {α : Building H 3 (δ.δ 0).δ} {h : α.IsMarked} {W₁ W₂ : Set α.dom.S} {hW : α.IsSplit h W₁ W₂} {x : R.S.A.X.PObj.Level 1} (C : UnionCuts R hW x) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {hF : R.S.A.E.IsScFredholmSectionFunctor R.F}
    {bp : orbits H → Q} (par : orbits H → ZMod 2) (o : DecoOrientation hF bp) : Prop :=
  ∀ (d₁ : Deco bp (Building.part hW.left)) (d₂ : Deco bp (Building.part hW.right)) (dc : Deco bp (Building.part (hW.isPart_inter C.top))), C.HasFrameSignAt hR par o d₁ d₂ dc

set_option maxHeartbeats 3200000 in
-- the types of the operators in the charts are large
include h hn hR in
/-- The operators at a solution are read in every chart point, and they are onto. -/
theorem PerturbationOver.exists_reads {β : Building H 3 (δ.δ 0).δ} (hβ : IsSolutionFor 𝒰 Λ β) {y : R.S.A.X.PObj.Level 1} (hy : R.g (R.S.A.X.PObj.levelVal 1 y) = buildingClass δ β) (p : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 y)) {L : Op R y} (hL : L ∈ branchOps R Λ y) :
    (∃ S ∈ p.linSet R.F, Polyfold.SBLocalization.Reads p L S) ∧ Surjective L := by
  obtain ⟨hF, hft⟩ := isTameFredholm_rep hn hR
  have hsec := hasScPlusSectionsThrough_rep R
  have hr : IsReducedOntoAtPt R.F (pullΛ R Λ) y := by
    obtain ⟨y', h1, -, -, -, hr⟩ := h.exists_level hR hF hβ hy
    exact R.S.A.X.PObj.levelVal_injective 1 h1 ▸ hr
  have hs := (h.exists_level hR hF hβ hy).choose_spec.2.1
  have hK := h.nonempty_kernelBranching hF hft (ConsistentPerturbation.mem_classPart_of_solution (R := R) hβ hy) (ConsistentPerturbation.pos_of_solution hR hF hβ hy)
  exact exists_reads_point hF hsec hK hs hr p hL

/-- `(-1)^{|N₂||P₁|}` for decorations with given lists. -/
theorem faceSign_empty_eq_unionSign {bp : orbits H → Q} {par : orbits H → ZMod 2} {v u : Building H 3 (δ.δ 0).δ} (d : Deco bp v) (d' : Deco bp u) : faceSign (emptyMatching v u) d d' par = unionSign par (d'.N.map u.data.orbit) (d.P.map v.data.orbit) := by
  have key : ∀ {β : Building H 3 (δ.δ 0).δ} (l : List β.dom.S), Weyl.wpar (Building.ptPar par β) l = ((l.map β.data.orbit).map (opar par)).sum := fun {β} l => by
    unfold Weyl.wpar
    rw [List.map_map]
    rfl
  rw [faceSign_empty, key, key]; rfl

/-- The common part of a union is not empty. -/
theorem UnionCuts.nonempty_inter {α : Building H 3 (δ.δ 0).δ} {h : α.IsMarked} {W₁ W₂ : Set α.dom.S} {hW : α.IsSplit h W₁ W₂} {x : R.S.A.X.PObj.Level 1} (C : UnionCuts R hW x) : (range (C.F.e 0) ∩ range (C.F.e 1)).Nonempty := by
  obtain ⟨z, hz⟩ := α.exists_pieceOf (sphereIdx h)
  have h1 : z ∈ C.g.φ.φ '' range (C.F.e 2) := by rw [C.range_e 2]; change z ∈ W₁ ∩ W₂; rw [hW.inter]; exact hz
  obtain ⟨w, hw, -⟩ := h1
  exact ⟨w, C.range_inter ▸ hw⟩

/-- A decoration with given lists of orbits at the ends. -/
theorem exists_deco_lists (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) (β : Building H 3 (δ.δ 0).δ) {LN LP : List (OrbitsStar H)} (hN : β.cls.1.2.2.1 = LN) (hP : β.cls.1.2.2.2 = LP) : ∃ d : Deco 𝔉.basePoint β, d.N.map β.data.orbit = LN ∧ d.P.map β.data.orbit = LP := by
  obtain ⟨d⟩ := nonempty_numDeco (bp := 𝔉.basePoint) le_rfl (δ.δ 0).pos (δ.δ 0).lt 𝔉.isBase_basePoint β
  obtain ⟨d', -, h3, h4⟩ := d.toDeco.exists_order (LN := LN) (LP := LP) hN hP
  exact ⟨d', h3, h4⟩

set_option maxHeartbeats 1600000 in
-- the types of the operators in the charts are large
/-- An operator at the part which is related to `L` vanishes on the image of the kernel of `L`. -/
theorem UnionCuts.eq_zero_of_related {α : Building H 3 (δ.δ 0).δ} {hm : α.IsMarked} {W₁ W₂ : Set α.dom.S} {hW : α.IsSplit hm W₁ W₂} {x : R.S.A.X.PObj.Level 1} (C : UnionCuts R hW x) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hse : IsSection R.S.A.P R.F) (hs : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet)
    {L : Op R x} {K : ∀ b, Op R (C.F.xb b)} (hL : C.germ.Related L K) {β : R.S.A.X.PObj.tangentFiber x} (hβ : L β = 0) (b : Fin 3) : K b (C.D b C.mem (C.cut_x b) β) = 0 := by
  obtain ⟨w, a1, a2⟩ := C.isRestr_cut hR hse hs β
  have h3 := hL w β a1 b _ (a2 b)
  rw [hβ, map_zero, map_zero] at h3
  exact StrongBundleChart.fiberLin_injective _ _ (h3.symm.trans (map_zero _).symm)

set_option maxHeartbeats 4000000 in
-- the types of the operators in the charts are large
include h hP in
/-- **The weighted oriented branches at the centre of the cut maps.** -/
theorem UnionCuts.isUnionBranches_centre {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) {hm : α.IsMarked} {W₁ W₂ : Set α.dom.S} {hW : α.IsSplit hm W₁ W₂} {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) (C : UnionCuts R hW x)
    (hU : C.HasFrameSign hR 𝔉.orbPar (limDeco hR (isTame_rep R) (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 (hasScPlusSectionsThrough_rep R) hn 𝔉.isBased_basePoint))
    {N₁ P₁ N₂ P₂ : List (OrbitsStar H)} (n₁ : (Building.part hW.left).cls.1.2.2.1 = N₁) (p₁ : (Building.part hW.left).cls.1.2.2.2 = P₁) (n₂ : (Building.part hW.right).cls.1.2.2.1 = N₂) (p₂ : (Building.part hW.right).cls.1.2.2.2 = P₂)
    {V : Set R.S.A.Obj} {Vb : Fin 3 → Set R.S.A.Obj} (hV : R.S.A.X.PObj.levelVal 1 x ∈ V) (hVb : ∀ b, R.S.A.X.PObj.levelVal 1 (C.F.xb b) ∈ Vb b) {o : ∀ y (hy : y ∈ R.S.A.X.PObj.smoothSet), Orx R.F (isTameFredholm_rep hn hR).1.2 y hy} {ob : ∀ (_ : Fin 3) y (hy : y ∈ R.S.A.X.PObj.smoothSet), Orx R.F (isTameFredholm_rep hn hR).1.2 y hy}
    (lo : IsListOrientation R hn hR 𝔉 V (N₂ ++ N₁) (P₂ ++ P₁) o) (l0 : IsListOrientation R hn hR 𝔉 (Vb 0) N₁ P₁ (ob 0)) (l1 : IsListOrientation R hn hR 𝔉 (Vb 1) N₂ P₂ (ob 1)) (l2 : IsListOrientation R hn hR 𝔉 (Vb 2) [] [] (ob 2))
    (hs : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hsb : ∀ b, R.S.A.X.PObj.levelVal 1 (C.F.xb b) ∈ R.S.A.X.PObj.smoothSet) :
    IsUnionBranches (isTameFredholm_rep hn hR).1.2 (pullΛ R Λ) (fun b => C.D b C.mem (C.cut_x b)) (o _ hs) (fun b => ob b _ (hsb b)) (unionSign 𝔉.orbPar N₂ P₁) := by
  have hF := (isTameFredholm_rep hn hR).1
  have hse : IsSection R.S.A.P R.F := hF.1.1.1
  obtain ⟨s₁, s₂⟩ := (hP.parts C.top hW).1 hα
  have sc := hP.inter C.top hW hα
  obtain ⟨-, κ, h1, h2⟩ := h.exists_branches_setup hR hF hα hW.left hW.right (hW.isPart_inter C.top) hW.union s₁ s₂ sc (hP.near C.top hW hα) hx C.F C.G C.isCommonGerm
  have hk : ∀ L ∈ branchOps R Λ x, ∀ β, L β = 0 → ∀ b, κ L b (C.D b C.mem (C.cut_x b) β) = 0 := fun L hL β hβ b => C.eq_zero_of_related hR hse hs (h1 L hL).2 hβ b
  have hz : (Building.part (hW.isPart_inter C.top)).inv = sphereInv := by
    refine (BuildingData.inv_restrict (hW.isPart_inter C.top) le_rfl (δ.δ 0).pos).trans ?_
    rw [hW.inter]; exact slab_sphereIdx hm C.top
  obtain ⟨d₁, e1, e2⟩ := exists_deco_lists 𝔉 _ n₁ p₁
  obtain ⟨d₂, e3, e4⟩ := exists_deco_lists 𝔉 _ n₂ p₂
  obtain ⟨dc, e5, e6⟩ := exists_deco_lists 𝔉 (Building.part (hW.isPart_inter C.top)) (LN := []) (LP := []) (congrArg (fun t => t.2.1) hz) (congrArg (fun t => t.2.2) hz)
  obtain ⟨f₁, f₂, fc, e, eN, eP, key⟩ := hU d₁ d₂ dc
  rw [e1, e3] at eN
  rw [e2, e4] at eP
  have hsb' : ∀ b, ∃ β : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ β ∧ R.g (R.S.A.X.PObj.levelVal 1 (C.F.xb b)) = buildingClass δ β := fun b => by
    fin_cases b
    exacts [⟨_, s₁, C.left⟩, ⟨_, s₂, C.right⟩, ⟨_, sc, C.common⟩]
  refine ⟨fun β b0 b1 => C.eq_zero_of_cut hR hse hs hsb C.nonempty_inter b0 b1, κ, fun L hL => ⟨(h1 L hL).1, hk L hL, ?_⟩, fun K _ => h2 K⟩
  intro m q p a b c ha hb hc hb0 hc0 i0 i1 i2 c1 c2 c3 c4
  have hfr : UnionFrames C.germ L (κ L) a b c (fun k i => C.D k C.mem (C.cut_x k) (a i)) (fun i => C.D 1 C.mem (C.cut_x 1) (b i)) (fun i => C.D 0 C.mem (C.cut_x 0) (c i)) :=
    { restr_a := fun i => C.isRestr_cut hR hse hs (a i)
      restr_b := fun i => ⟨_, C.isRestr_cut hR hse hs (b i), (hb0 i).1, rfl, (hb0 i).2⟩
      restr_c := fun i => ⟨_, C.isRestr_cut hR hse hs (c i), rfl, (hc0 i).1, (hc0 i).2⟩
      ker_a := ha, ker_b := hb, ker_c := hc, indep₀ := i0, indep₁ := i1, indep₂ := i2, card := c1, card₀ := c2, card₁ := c3, card₂ := c4 }
  have rb := fun b => let ⟨_, h1', h2'⟩ := hsb' b; h.exists_reads hn hR h1' h2' ((UnionSetup.partGerm C.G hR hF.1.1.1).pointb hsb b) ((h1 L hL).1 b)
  have r := h.exists_reads hn hR hα hx ((UnionSetup.partGerm C.G hR hF.1.1.1).point hs) hL
  have main := key hs hsb L (κ L) (h1 L hL).2 r.1 (fun b => (rb b).1) r.2 (fun b => (rb b).2) hfr
  rw [decoFrameSign_eq hs, decoFrameSign_eq (hsb 0), decoFrameSign_eq (hsb 1), decoFrameSign_eq (hsb 2), faceSign_empty_eq_unionSign, e2, e3] at main
  have k : limDeco hR (isTame_rep R) (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 (hasScPlusSectionsThrough_rep R) hn 𝔉.isBased_basePoint x C.F.T e hs = o _ hs := lo C.F.T C.F.T.mem hV hs e.num ⟨eN, eP⟩
  have k0 : limDeco hR (isTame_rep R) (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 (hasScPlusSectionsThrough_rep R) hn 𝔉.isBased_basePoint (C.F.xb 0) (C.F.Tb 0) (d₁.map f₁) (hsb 0) = ob 0 _ (hsb 0) :=
    l0 (C.F.Tb 0) (C.F.Tb 0).mem (hVb 0) (hsb 0) (d₁.map f₁).num ⟨(Deco.Along.map f₁ d₁).orbits.1.trans e1, (Deco.Along.map f₁ d₁).orbits.2.trans e2⟩
  have k1 : limDeco hR (isTame_rep R) (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 (hasScPlusSectionsThrough_rep R) hn 𝔉.isBased_basePoint (C.F.xb 1) (C.F.Tb 1) (d₂.map f₂) (hsb 1) = ob 1 _ (hsb 1) :=
    l1 (C.F.Tb 1) (C.F.Tb 1).mem (hVb 1) (hsb 1) (d₂.map f₂).num ⟨(Deco.Along.map f₂ d₂).orbits.1.trans e3, (Deco.Along.map f₂ d₂).orbits.2.trans e4⟩
  have k2 : limDeco hR (isTame_rep R) (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 (hasScPlusSectionsThrough_rep R) hn 𝔉.isBased_basePoint (C.F.xb 2) (C.F.Tb 2) (dc.map fc) (hsb 2) = ob 2 _ (hsb 2) :=
    l2 (C.F.Tb 2) (C.F.Tb 2).mem (hVb 2) (hsb 2) (dc.map fc).num ⟨(Deco.Along.map fc dc).orbits.1.trans e5, (Deco.Along.map fc dc).orbits.2.trans e6⟩
  rw [k, k0, k1, k2] at main
  exact main

/-! ## 3. The branches at all solutions near `x` -/

include h hP in
/-- **Compatible charts at all solutions near `x`**, with cut maps which differ from the given ones by morphisms; the three parts are solutions with one floor, of the same classes. -/
theorem UnionCuts.eventually_recentre (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hn : 2 ≤ n) (hm : ∀ γ : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ γ → γ.IsMarked) {α : Building H 3 (δ.δ 0).δ} {ha : α.IsMarked} {W₁ W₂ : Set α.dom.S} {hW : α.IsSplit ha W₁ W₂} {x : R.S.A.X.PObj.Level 1} (C : UnionCuts R hW x) :
    ∀ᶠ a in 𝓝 (R.S.A.X.PObj.levelVal 1 x), IsOneSol R 𝒰 Λ a → a ∈ C.O ∧ IsSolutionFor 𝒰 Λ (C.F.T.bld a) ∧ R.g a = buildingClass δ (C.F.T.bld a) ∧ a ∈ R.S.A.X.PObj.smoothSet ∧ (∃ y₀, R.S.A.X.PObj.levelVal 1 y₀ = a) ∧ ∀ y : R.S.A.X.PObj.Level 1, R.S.A.X.PObj.levelVal 1 y = a →
      ∃ (h'' : (C.F.T.bld (R.S.A.X.PObj.levelVal 1 y)).IsMarked) (hV'' : (C.F.T.bld (R.S.A.X.PObj.levelVal 1 y)).IsSplit h'' (C.F.partSet 0 (R.S.A.X.PObj.levelVal 1 y)) (C.F.partSet 1 (R.S.A.X.PObj.levelVal 1 y))) (C' : UnionCuts R hV'' y),
        (∀ k, ∀ᶠ a in 𝓝 (R.S.A.X.PObj.levelVal 1 y), ∃ ψ : R.S.A.Mor, R.S.A.X.src ψ = C'.cut k a ∧ R.S.A.X.tgt ψ = C.cut k a) ∧ (Building.part hV''.left).cls = (Building.part hW.left).cls ∧ (Building.part hV''.right).cls = (Building.part hW.right).cls ∧
          ∀ b, ∃ β, IsSolutionFor 𝒰 Λ β ∧ β.data.top = 0 ∧ R.g (R.S.A.X.PObj.levelVal 1 (C'.F.xb b)) = buildingClass δ β := by
  have hF := (isTameFredholm_rep hn hR).1
  have hi : (Building.part (hW.isPart_inter C.top)).inv = sphereInv := by
    refine (BuildingData.inv_restrict (hW.isPart_inter C.top) le_rfl (δ.δ 0).pos).trans ?_
    rw [hW.inter]; exact slab_sphereIdx ha C.top
  filter_upwards [(C.F.isCut C.G).2.eventually_nhds, C.eventually_parts_iso hm hi] with a hn' hpt hsol
  obtain ⟨γ, hγ, -, sγ⟩ := hsol
  have haT := hn'.self_of_nhds.1
  have haβ : R.g a = buildingClass δ (C.F.T.bld a) := (buildingClass_bld C.F.T haT).symm
  obtain ⟨eγ⟩ := buildingClass_eq.1 (hγ.symm.trans haβ)
  have sβ : IsSolutionFor 𝒰 Λ (C.F.T.bld a) := sγ.iso ⟨eγ⟩
  obtain ⟨-, ht, h', hV₀, -, -, c0, c1⟩ := hpt _ (Building.Iso.refl _) sβ
  have hV' : (C.F.T.bld a).IsSplit h' (C.F.partSet 0 a) (C.F.partSet 1 a) := hV₀
  have c0' : (Building.part hV'.left).cls = (Building.part hW.left).cls := c0
  have c1' : (Building.part hV'.right).cls = (Building.part hW.right).cls := c1
  obtain ⟨y₀, hy₀, hsa, -⟩ := h.exists_level hR hF sβ haβ
  have hcyl := fun z => h'.not_isTrivialCyl le_rfl (δ.δ 0).pos ht z
  obtain ⟨s₁, s₂⟩ := (hP.parts ht hV').1 sβ
  have sc := hP.inter ht hV' sβ
  refine ⟨hn'.self_of_nhds.2.1, sβ, haβ, hsa, ⟨y₀, hy₀⟩, ?_⟩
  rintro y rfl
  obtain ⟨C', hψ⟩ := C.exists_recentre hsa hcyl hV' hn'
  refine ⟨h', hV', C', hψ, c0', c1', fun b => ?_⟩
  fin_cases b
  exacts [⟨_, s₁, Nat.sub_self _, C'.left⟩, ⟨_, s₂, Nat.sub_self _, C'.right⟩, ⟨_, sc, Nat.sub_self _, C'.common⟩]


set_option maxHeartbeats 4000000 in
-- the types of the operators in the charts are large
include h hP in
/-- **The weighted oriented branches at all solutions near `x`, through the same cut maps**, from the sign rule for frames at the centres. All solutions have a marked sphere. -/
theorem hasUnionBranches (hm : ∀ γ : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ γ → γ.IsMarked) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0))
    (hU : ∀ (α : Building H 3 (δ.δ 0).δ) (k : α.IsMarked) (W₁ W₂ : Set α.dom.S) (hW : α.IsSplit k W₁ W₂) (x : R.S.A.X.PObj.Level 1) (C : UnionCuts R hW x), R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet → R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α →
      C.HasFrameSign hR 𝔉.orbPar (limDeco hR (isTame_rep R) (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 (hasScPlusSectionsThrough_rep R) hn 𝔉.isBased_basePoint)) : HasUnionBranches 𝒰 Λ hn hR 𝔉 := by
  intro α ha W₁ W₂ hW hα x hx C N₁ P₁ N₂ P₂ n₁ p₁ n₂ p₂ V Vb hV hxV hxb o ob lo l0 l1 l2 hob
  have hF := (isTameFredholm_rep hn hR).1
  have hse : IsSection R.S.A.P R.F := hF.1.1.1
  have hsec := hasScPlusSectionsThrough_rep R
  have hcut : ∀ b, ∀ᶠ a in 𝓝 (R.S.A.X.PObj.levelVal 1 x), C.cut b a ∈ Vb b := fun b =>
    ((C.smooth_cut b).continuousOn.continuousAt (C.isOpen_O.mem_nhds C.mem)).eventually_mem (by rw [C.cut_x]; exact (hob b).isOpen.mem_nhds (hxb b))
  filter_upwards [C.eventually_recentre h hP hR hn hm, hV.mem_nhds hxV, eventually_all.2 hcut] with a hrec haV hab hsol
  obtain ⟨-, sβ, haβ, -, ⟨y₀, hy₀⟩, main⟩ := hrec hsol
  refine ⟨fun b => ?_, ?_⟩
  · obtain ⟨h'', hV'', C', hψ, e0, e1, hb⟩ := main y₀ hy₀
    obtain ⟨β, hβ, htβ, hbβ⟩ := hb b
    obtain ⟨ψ, k1, k2⟩ := (hψ b).self_of_nhds
    rw [C'.cut_x, hy₀] at *
    refine ⟨β, ?_, htβ, hβ⟩
    rw [← hbβ, ← k1, ← k2]
    exact ((g_eq_iff R).2 (R.S.A.X.π_eq_π_iff.2 ⟨ψ, rfl, rfl⟩)).symm
  · rintro y yb rfl hy hk hs hsb
    obtain ⟨h'', hV'', C', hψ, e0, e1, hb⟩ := main y rfl
    choose σ hσ i1 i2 i3 using fun b => C.exists_mor_D hR hse hs C' (hψ b) hy (hk b)
    have hsb' : ∀ b, R.S.A.X.PObj.levelVal 1 (C'.F.xb b) ∈ R.S.A.X.PObj.smoothSet := fun b => let ⟨_, k1, _, k2⟩ := hb b; (h.exists_level hR hF k1 k2).choose_spec.2.1
    have hmb : ∀ b, R.S.A.X.PObj.levelVal 1 (C'.F.xb b) ∈ Vb b := fun b => by
      rw [i1 b, ← R.S.A.X.tgt_inv]
      refine R.S.A.X.isSaturated_iff.1 (hob b).saturated _ ?_
      rw [R.S.A.X.src_inv, ← i2 b, ← hk b]; exact hab b
    have H := C'.isUnionBranches_centre h hP hn hR sβ haβ (hU _ _ _ _ _ _ C' hs haβ) ((congrArg (fun t : BClass H => t.1.2.2.1) e0).trans n₁) ((congrArg (fun t : BClass H => t.1.2.2.2) e0).trans p₁) ((congrArg (fun t : BClass H => t.1.2.2.1) e1).trans n₂) ((congrArg (fun t : BClass H => t.1.2.2.2) e1).trans p₂)
      haV hmb lo l0 l1 l2 hs hsb'
    have H' := H.of_mor hF hsec isWFunctor_pullΛ hσ i1 i2 (fun b => let ⟨_, k1, _, k2⟩ := hb b; h.nonempty_localLinData (k2 ▸ k1.1)) (τ := fun b => C.D b hy (hk b)) (fun b β => i3 b β) (hxb := hsb)
    have e : (fun b => R.S.A.E.orMor hF hsec (σ b) (i1 b).symm (i2 b).symm (hsb' b) (hsb b) (ob b _ (hsb' b))) = fun b => ob b _ (hsb b) := funext fun b => orMor_eq_of_isOrientationOver (hob b) (σ b) (i1 b).symm (i2 b).symm (hmb b) (hsb' b) (hsb b)
    rw [e] at H'
    exact H'

set_option maxHeartbeats 4000000 in
-- the types of the operators in the charts are large
include h hP in
/-- **The operators at the parts of a union**: near an object over a union the maps to the parts take solutions with one floor to solutions with one floor, and the kernel of each operator of the linearization into the kernel of an operator at the part. -/
theorem UnionCuts.eventually_kernels (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hn : 2 ≤ n) (hm : ∀ γ : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ γ → γ.IsMarked) {α : Building H 3 (δ.δ 0).δ} {ha : α.IsMarked} {W₁ W₂ : Set α.dom.S} {hW : α.IsSplit ha W₁ W₂} {x : R.S.A.X.PObj.Level 1} (C : UnionCuts R hW x) :
    ∀ᶠ a in 𝓝 (R.S.A.X.PObj.levelVal 1 x), IsOneSol R 𝒰 Λ a → (∀ b, IsOneSol R 𝒰 Λ (C.cut b a)) ∧
      ∀ y : R.S.A.X.PObj.Level 1, R.S.A.X.PObj.levelVal 1 y = a → ∀ L ∈ branchOps R Λ y, ∀ (b : Fin 3) (y' : R.S.A.X.PObj.Level 1), R.S.A.X.PObj.levelVal 1 y' = C.cut b a →
        ∃ L' ∈ branchOps R Λ y', ∀ v : R.S.A.X.PObj.tangentFiber y, L v = 0 → ∀ v' : R.S.A.X.PObj.tangentFiber y', v'.1 = tangentMapOn (C.smooth_cut b) v.1 → L' v' = 0 := by
  have hF := (isTameFredholm_rep hn hR).1
  have hse : IsSection R.S.A.P R.F := hF.1.1.1
  filter_upwards [C.eventually_recentre h hP hR hn hm] with a hrec hsol
  obtain ⟨haO, sβ, haβ, hsa, ⟨y₀, hy₀⟩, main⟩ := hrec hsol
  refine ⟨fun b => ?_, ?_⟩
  · obtain ⟨h'', hV'', C', hψ, e0, e1, hb⟩ := main y₀ hy₀
    obtain ⟨β, hβ, htβ, hbβ⟩ := hb b
    obtain ⟨ψ, k1, k2⟩ := (hψ b).self_of_nhds
    rw [C'.cut_x, hy₀] at *
    refine ⟨β, ?_, htβ, hβ⟩
    rw [← hbβ, ← k1, ← k2]
    exact ((g_eq_iff R).2 (R.S.A.X.π_eq_π_iff.2 ⟨ψ, rfl, rfl⟩)).symm
  · rintro y rfl L hL b y' hy'
    obtain ⟨h'', hV'', C', hψ, e0, e1, hb⟩ := main y rfl
    obtain ⟨σ, hσ, i1, i2, i3⟩ := C.exists_mor_D hR hse hsa C' (hψ b) haO hy'.symm
    obtain ⟨s₁, s₂⟩ := (hP.parts C'.top hV'').1 sβ
    have sc := hP.inter C'.top hV'' sβ
    obtain ⟨-, κ, h1, -⟩ := h.exists_branches_setup hR hF sβ hV''.left hV''.right (hV''.isPart_inter C'.top) hV''.union s₁ s₂ sc (hP.near C'.top hV'' sβ) haβ C'.F C'.G C'.isCommonGerm
    obtain ⟨β, hβ, -, hbβ⟩ := hb b
    refine ⟨conjOp σ hσ i1 i2 (κ L b), conjOp_mem_support hF isWFunctor_pullΛ σ hσ i1 i2 (h.nonempty_localLinData (hbβ ▸ hβ.1)) ((h1 L hL).1 b), fun v hv v' hv' => ?_⟩
    obtain rfl : v' = C.D b haO hy'.symm v := Subtype.ext (hv'.trans (tangentMapOnCLM_apply (C.smooth_cut b) haO hy'.symm v).symm)
    rw [i3 v]
    exact (mem_ker_conjOp σ hσ i1 i2).2 (C'.eq_zero_of_related hR hse hsa (h1 L hL).2 hv b)

end Centre

end SFT
