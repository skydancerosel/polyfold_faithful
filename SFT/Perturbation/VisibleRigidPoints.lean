import SFT.Building.NearIdentityPoints
import SFT.Perturbation.VisibleRigidGerm

/-!
# Isomorphisms of the domains close to the identity preserve the constraint points

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 10 and §18.3.

Let `p_n → p₀` be parameters for the gluing of a building, `p'_n` other parameters which satisfy the constraints, and `ψ_n` isomorphisms of the glued **surfaces** which converge to the identity. In `NearIdentityPoints.lean`
the maps of the two glued buildings correspond under `ψ_n`, and the `p'_n` converge. Here the maps correspond only at the points which are mapped to the constraint points and to the anchors, `p₀` need not be the centre, and nothing is assumed on the convergence of the `p'_n`.

* `BuildingFamily.AgreesAtPts`: the maps correspond at these points, up to a shift on every floor.
* `BuildingFamily.conFun_move_pts`: then `E(p, x) = 0` for the points `x = ψ⁻¹(Ξ)`.
* **`BuildingFamily.eventually_parO_eq_pts`**: for large `n` the two surfaces have the same parameters and `ψ_n = Id`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {I : Type} [Fintype I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P F₀ : Set (NodedSurface.sigma Y).S}

namespace BuildingFamily

variable {𝓕 : BuildingFamily B P F₀} {A : Anchors B} {L : BaseLoops B N} {ℛ : RN N → RN N} {K : Constraints (E := E) 𝓕.𝔅 A L.emb ℛ} {β : ℝ → ℝ} {g : ∀ c, MovingGerm (𝓕.T.F c)}

variable (K L β) in
/-- **The maps of the glued buildings correspond at the constraint points and the anchors**: if `ψ([y]) = [y']`, where `y'` is a constraint point or an anchor, then the values at `y` and `y'` are equal up to a shift which depends on the floor only. -/
def AgreesAtPts {p p' : (𝓕.PSp N hB) 0} (ψ : (multi (𝓕.T.member (𝓕.parO p))).Iso (multi (𝓕.T.member (𝓕.parO p')))) : Prop :=
  ∃ s : ℕ → ℝ, ∀ c (y y' : (Y c).S), y ∈ (𝓕.S.G c).𝒟.dom (𝓕.T.plumb (𝓕.parO p) c) → ((⟨c, y'⟩ : (NodedSurface.sigma Y).S) ∈ K.pts ∨ ∃ i, (⟨c, y'⟩ : (NodedSurface.sigma Y).S) ∈ A.Υ i) →
    ψ.φ (𝓕.T.pr (𝓕.parO p) c y) = 𝓕.T.pr (𝓕.parO p') c y' →
      repVal 𝓕.𝔅 L β p'.1 ⟨c, y'⟩ = ((repVal 𝓕.𝔅 L β p.1 ⟨c, y⟩).1 + s (floorIndex p'.1.1 (B.floor ⟨c, y'⟩)), (repVal 𝓕.𝔅 L β p.1 ⟨c, y⟩).2)

/-- **`E(p, x) = 0` for the points `x = ψ⁻¹(Ξ)`**, if `ψ` is given by the germ `φ_{o,x}`, the constraints hold for `p'`, and the maps correspond at the constraint points and the anchors. -/
theorem conFun_move_pts (hβ : IsCutoff β) (hA : ∀ i, ∀ υ ∈ A.Υ i, υ.2 ∉ (𝓕.S.G υ.1).𝒟.union) {p p' : (𝓕.PSp N hB) 0} (h : GlueReg p.1) (h' : GlueReg p'.1)
    (hO : ∀ c, 𝓕.famPar p c ∈ (𝓕.T.F c).O) (hO' : ∀ c, 𝓕.famPar p' c ∈ (𝓕.T.F c).O) {ψ : (multi (𝓕.T.member (𝓕.parO p))).Iso (multi (𝓕.T.member (𝓕.parO p')))} (S : AgreesAtPts L K β ψ)
    (hs : K.Sat L hB p'.1.2.2) (ξ : K.pts → E2)
    (hξ : ∀ z : K.pts, 𝓕.conPt K ξ z ∉ (𝓕.S.G z.1.1).𝒟.union ∧ ψ.φ (𝓕.T.pr (𝓕.parO p) z.1.1 (𝓕.conPt K ξ z)) = 𝓕.T.pr (𝓕.parO p') z.1.1 z.1.2)
    (hinv : ∀ c ζ, (g c).φ (𝓕.conTau K (p, ξ) c) ((g c).inv (𝓕.conTau K (p, ξ) c) ζ) = ζ)
    (hφ : ∀ c, ∀ y y', (g c).φ (𝓕.conTau K (p, ξ) c) ((𝓕.S.G c).𝒟.proj (𝓕.T.plumb (𝓕.parO p) c) y) =
      (𝓕.S.G c).𝒟.proj ((𝓕.T.F c).c .exponential ((g c).μ (𝓕.conTau K (p, ξ) c))) y' → ψ.φ (𝓕.T.pr (𝓕.parO p) c y) = 𝓕.T.pr (𝓕.parO p') c y') :
    𝓕.conFun K β g (p, ξ) = 0 := by
  obtain ⟨s, hval⟩ := S
  have hd : ∀ {c : I} {y : (Y c).S} (o : 𝓕.T.Par), y ∉ (𝓕.S.G c).𝒟.union → y ∈ (𝓕.S.G c).𝒟.dom (𝓕.T.plumb o c) := fun o hy =>
    mem_dom_of_not_mem fun x hx => hy (mem_union.2 ⟨x, disk_subset_cdisk _ _ hx⟩)
  -- the values at a point `y` which is mapped to a constraint point or an anchor `y'` on the floor `i`
  have key : ∀ (c : I) (y y' : (Y c).S), y ∈ (𝓕.S.G c).𝒟.dom (𝓕.T.plumb (𝓕.parO p) c) → y' ∉ (𝓕.S.G c).𝒟.union → (⟨c, y'⟩ : (NodedSurface.sigma Y).S) ∉ B.punct →
      ((⟨c, y'⟩ : (NodedSurface.sigma Y).S) ∈ K.pts ∨ ∃ i, (⟨c, y'⟩ : (NodedSurface.sigma Y).S) ∈ A.Υ i) → ψ.φ (𝓕.T.pr (𝓕.parO p) c y) = 𝓕.T.pr (𝓕.parO p') c y' →
      𝓕.gval L β p c ((𝓕.S.G c).𝒟.proj _ y) = ((mapOf δ 𝓕.𝔅 L hB p'.1.2.2 ⟨c, y'⟩).1 + (gluedShift p'.1.1 (flo hB ⟨c, y'⟩) - s (floorIndex p'.1.1 (B.floor ⟨c, y'⟩))),
        (mapOf δ 𝓕.𝔅 L hB p'.1.2.2 ⟨c, y'⟩).2) := fun c y y' hy hy' hp hK hψ => by
    have h1 := hval c y y' hy hK hψ
    rw [repVal_core hβ h' hO' (y := ⟨c, y'⟩) hy' hp] at h1
    rw [gval_proj hβ h hO hy]
    refine Prod.ext ?_ (congrArg Prod.snd h1).symm
    have h2 := congrArg Prod.fst h1
    simp only [tShift] at h2
    change _ = _ + (_ - _)
    linarith
  funext z
  have hz := 𝓕.con_notMem_union K hB z
  have hzp : z.1 ∉ B.punct := K.notMem_punct z.2 (K.self_mem z.2)
  set t : ℝ := gluedShift p'.1.1 (flo hB z.1) - s (floorIndex p'.1.1 (B.floor z.1)) with ht
  have k1 : 𝓕.conVal K β (p, ξ) z.1.1 ((𝓕.S.G z.1.1).𝒟.proj _ (𝓕.conPt K ξ z)) = ((mapOf δ 𝓕.𝔅 L hB p'.1.2.2 z.1).1 + t, (mapOf δ 𝓕.𝔅 L hB p'.1.2.2 z.1).2) :=
    key z.1.1 _ z.1.2 (hd _ (hξ z).1) hz hzp (.inl z.2) (hξ z).2
  have k2 : 𝓕.conMean K β g (p, ξ) (flo hB z.1) = anchorLevel 𝓕.𝔅 L hB A p'.1.2.2 (flo hB z.1) + t := by
    refine conMean_eq (w := fun υ => (mapOf δ 𝓕.𝔅 L hB p'.1.2.2 υ).1) rfl fun υ hυ => ?_
    obtain ⟨y, hy, he⟩ := 𝓕.T.exists_rep (𝓕.parO p) υ.1
      ((g υ.1).inv (𝓕.conTau K (p, ξ) υ.1) ((𝓕.S.G υ.1).𝒟.proj ((𝓕.T.F υ.1).c .exponential ((g υ.1).μ (𝓕.conTau K (p, ξ) υ.1))) υ.2))
    have h1 := key υ.1 y υ.2 hy (hA _ υ hυ) (A.off _ υ hυ) (.inr ⟨_, hυ⟩) (hφ υ.1 y υ.2 ((congrArg _ he).trans (hinv _ _)))
    have h2 : flo hB υ = flo hB z.1 := Fin.ext (A.floor _ υ hυ)
    have h3 : B.floor υ = B.floor z.1 := A.floor _ υ hυ
    refine (congrArg (fun ζ => (𝓕.gval L β p υ.1 ζ).1) he).symm.trans ((congrArg Prod.fst h1).trans ?_)
    change _ + (gluedShift _ (flo hB υ) - s (floorIndex _ (B.floor υ))) = _
    rw [h2, h3]
    rfl
  rw [conFun, k1, k2]
  exact ((K.type z.1).eqn_shift _ _ _).trans (((K.type z.1).sat_iff_eqn (hs z.1 z.2).1).1 (hs z.1 z.2))

/-- The conditions of 9.2 at `p` contain the conditions on the germs `φ_{o,x}` at the parameter of `p`. -/
theorem GoodAt.germAt {p : (𝓕.PSp N hB) 0} (h : 𝓕.GoodAt K β g p) : FamilySystem.GermAt (T := 𝓕.T) g (𝓕.parO p) := by
  have e : 𝓕.parO p = fun c => ⟨_, h.param c⟩ := funext fun c => optO_eq _ (h.param c)
  rw [e]
  exact ⟨h.germ, h.ident⟩

/-- **For large `n` the isomorphism `ψ_n` is the identity**, if the maps correspond at the constraint points and the anchors: the two surfaces have the same parameters `(ã, v)`, and `ψ_n = Id`. The parameters `p_n` converge to `p₀`; no convergence of the `p'_n` is assumed. -/
theorem eventually_parO_eq_pts [∀ c, Fintype (markedPieces B P c).marks] {ι : Type} {𝒰 : Ultrafilter ι} (hβ : IsCutoff β) (hA : ∀ i, ∀ υ ∈ A.Υ i, υ.2 ∉ (𝓕.S.G υ.1).𝒟.union)
    (hα : ∀ c, (markedPieces B P c).Admissible) (hst : ∀ c, (markedPieces B P c).IsStable) (hKP : (K.pts : Set (NodedSurface.sigma Y).S) = P) {p₀ : (𝓕.PSp N hB) 0}
    (hg : ∀ᶠ p in 𝓝 p₀, 𝓕.GoodAt K β g p) {p p' : ι → (𝓕.PSp N hB) 0} (hp : Tendsto p 𝒰 (𝓝 p₀)) (ho : Tendsto (fun n => 𝓕.parO (p n)) 𝒰 (𝓝 (𝓕.parO p₀)))
    (hr : ∀ n, (p n).1 ∈ glueDom hB) (hr' : ∀ n, (p' n).1 ∈ glueDom hB) (hO' : ∀ n c, 𝓕.famPar (p' n) c ∈ (𝓕.T.F c).O) (hs : ∀ n, K.Sat L hB (p n).1.2.2) (hs' : ∀ n, K.Sat L hB (p' n).1.2.2)
    (ψ : ∀ n, (multi (𝓕.T.member (𝓕.parO (p n)))).Iso (multi (𝓕.T.member (𝓕.parO (p' n))))) (hmk : ∀ᶠ n in 𝒰, ∀ l, l ≠ PointLabel.extra → (ψ n).φ '' multiMarks (𝓕.T.member (𝓕.parO (p n))) l = multiMarks (𝓕.T.member (𝓕.parO (p' n))) l)
    (hval : ∀ᶠ n in 𝒰, AgreesAtPts L K β (ψ n)) (hS : FamilySystem.TendsId 𝒰 ψ) :
    ∀ᶠ n in 𝒰, 𝓕.parO (p' n) = 𝓕.parO (p n) ∧ ∀ c, ∀ y ∈ (𝓕.S.G c).𝒟.dom (𝓕.T.plumb (𝓕.parO (p n)) c), (ψ n).φ (𝓕.T.pr (𝓕.parO (p n)) c y) = 𝓕.T.pr (𝓕.parO (p' n)) c y := by
  classical
  have g₀ := hg.self_of_nhds
  have hoff : ∀ c (i : (markedPieces B P c).marks), i.1 ∉ (𝓕.S.G c).𝒟.union := fun c i hi => Set.disjoint_left.1 (𝓕.T.F c).off_marks hi i.2
  have hU : ∀ c (i : (markedPieces B P c).marks), (𝓕.S.G c).𝒟.unionᶜ ∈ 𝓝 i.1 := fun c i => (isClosed_union (𝒟 := (𝓕.S.G c).𝒟)).isOpen_compl.mem_nhds (hoff c i)
  -- the points which are mapped to the marked points
  choose q hq hψ using fun c (i : (markedPieces B P c).marks) => hS.bwd c i.1 (hoff c i) (fun _ => i.1) tendsto_const_nhds
  let x : ι → ∀ c, (markedPieces B P c).marks → (Y c).S := fun n c i => if (⟨c, i.1⟩ : (NodedSurface.sigma Y).S) ∈ K.pts then q c i n else i.1
  have hxq : ∀ {n c} {i : (markedPieces B P c).marks}, (⟨c, i.1⟩ : (NodedSurface.sigma Y).S) ∈ K.pts → x n c i = q c i n := fun h => if_pos h
  have hx1 : ∀ {n c} {i : (markedPieces B P c).marks}, (⟨c, i.1⟩ : (NodedSurface.sigma Y).S) ∉ K.pts → x n c i = i.1 := fun h => if_neg h
  have hx : ∀ c i, Tendsto (fun n => x n c i) 𝒰 (𝓝 i.1) := fun c i => by
    by_cases h : (⟨c, i.1⟩ : (NodedSurface.sigma Y).S) ∈ K.pts
    · simp only [hxq h]; exact hq c i
    · simp only [hx1 h]; exact tendsto_const_nhds
  have hm : ∀ᶠ n in 𝒰, ∀ c i, (ψ n).φ (𝓕.T.pr (𝓕.parO (p n)) c (x n c i)) = 𝓕.T.pr (𝓕.parO (p' n)) c i.1 := by
    refine eventually_all.2 fun c => eventually_all.2 fun i => ?_
    by_cases h : (⟨c, i.1⟩ : (NodedSurface.sigma Y).S) ∈ K.pts
    · filter_upwards [hψ c i] with n a; rw [hxq h]; exact a
    · -- a puncture or a marked point of the building: the points of one label are discrete
      obtain ⟨l, hl⟩ := mem_iUnion.1 i.2
      have hle : l ≠ PointLabel.extra := by
        rintro rfl
        exact h (Finset.mem_coe.1 (hKP.symm.subset (show (⟨c, i.1⟩ : (NodedSurface.sigma Y).S) ∈ P from hl)))
      have hT : ∀ᶠ y in 𝓝 i.1, ∀ j : (markedPieces B P c).marks, y = j.1 → j = i := eventually_all.2 fun j => by
        by_cases hj : j = i
        · exact .of_forall fun _ _ => hj
        · filter_upwards [isOpen_ne.mem_nhds (show i.1 ≠ j.1 from fun e => hj (Subtype.ext e.symm))] with y hy e
          exact absurd e hy
      filter_upwards [hψ c i, (hq c i).eventually hT, (hq c i).eventually (hU c i), hmk] with n a1 a2 a3 a4
      rw [hx1 h]
      have h1 : 𝓕.T.pr (𝓕.parO (p' n)) c i.1 ∈ multiMarks (𝓕.T.member (𝓕.parO (p' n))) l := ⟨i.1, hl, rfl⟩
      rw [← a4 l hle] at h1
      obtain ⟨ζ, hζ, he⟩ := h1
      obtain rfl : ζ = 𝓕.T.pr (𝓕.parO (p n)) c (q c i n) := (ψ n).φ.injective (he.trans a1.symm)
      obtain ⟨j, hj, hje⟩ : ∃ j ∈ (markedPieces B P c).P l, (𝓕.S.G c).𝒟.proj (𝓕.T.plumb (𝓕.parO (p n)) c) j = (𝓕.S.G c).𝒟.proj (𝓕.T.plumb (𝓕.parO (p n)) c) (q c i n) := hζ
      have h2 : q c i n = j := FamilySystem.pr_inj (𝓕.parO (p n)) a3 (𝓕.T.marks_dom _ c (mem_iUnion.2 ⟨l, hj⟩)) (congrArg (Sigma.mk c) hje.symm)
      have h3 : j = i.1 := congrArg Subtype.val (a2 ⟨j, mem_iUnion.2 ⟨l, hj⟩⟩ h2)
      rw [h2, h3] at a1
      exact a1
  -- the coordinates of these points
  have hmem : ∀ z : K.pts, z.1.2 ∈ (markedPieces B P z.1.1).marks := fun z => mem_marks_markedPieces.2 (Or.inr (hKP.subset (Finset.mem_coe.2 z.2)))
  let ξ : ι → K.pts → E2 := fun n z => chartAt (H := E2) (M := (Y z.1.1).S) z.1.2 (x n z.1.1 ⟨z.1.2, hmem z⟩)
  have hξ : Tendsto ξ 𝒰 (𝓝 (𝓕.xiZero K)) := tendsto_pi_nhds.2 fun z => ((chartAt (H := E2) (M := (Y z.1.1).S) z.1.2).continuousAt (mem_chart_source E2 _)).tendsto.comp (hx _ ⟨z.1.2, hmem z⟩)
  have hsrc : ∀ᶠ n in 𝒰, ∀ c (i : (markedPieces B P c).marks), x n c i ∈ (chartAt (H := E2) (M := (Y c).S) i.1).source := eventually_all.2 fun c => eventually_all.2 fun i =>
    (hx c i).eventually ((chartAt E2 i.1).open_source.mem_nhds (mem_chart_source E2 i.1))
  have hτ : ∀ᶠ n in 𝒰, (∀ z, 𝓕.conPt K (ξ n) z = x n z.1.1 ⟨z.1.2, hmem z⟩) ∧ ∀ c, 𝓕.conTau K (p n, ξ n) c = movePar (𝓕.T.F c) (𝓕.parO (p n) c) (x n c) := by
    filter_upwards [hsrc] with n a
    refine ⟨fun z => (chartAt (H := E2) (M := (Y z.1.1).S) z.1.2).left_inv (a _ ⟨z.1.2, hmem z⟩), fun c => ?_⟩
    refine congrArg (movePar (𝓕.T.F c) (𝓕.parO (p n) c)) (funext fun i => ?_)
    change (chartAt E2 i.1).symm (𝓕.moveXi K (ξ n) c i) = x n c i
    by_cases h : (⟨c, i.1⟩ : (NodedSurface.sigma Y).S) ∈ K.pts
    · rw [show 𝓕.moveXi K (ξ n) c i = ξ n ⟨_, h⟩ from dif_pos h]
      exact (chartAt E2 i.1).left_inv (a c i)
    · rw [show 𝓕.moveXi K (ξ n) c i = movePtZero (markedPieces B P c) i from dif_neg h, hx1 h]
      exact (chartAt E2 i.1).left_inv (mem_chart_source E2 _)
  have hgerm := hS.eq_germ_at hα hst g g₀.germAt ho hx hm
  have ht : ∀ᶠ n in 𝒰, ∀ c, ∀ ζ, (g c).φ (movePar (𝓕.T.F c) (𝓕.parO (p n) c) (x n c)) ((g c).inv (movePar (𝓕.T.F c) (𝓕.parO (p n) c) (x n c)) ζ) = ζ := eventually_all.2 fun c => by
    filter_upwards [(FamilySystem.tendsto_movePar ho hx c).eventually (g₀.germAt.smooth c)] with n a
    obtain ⟨χ, hχ⟩ := a.iso
    exact rightInverse_invFun fun y => by obtain ⟨x, hx⟩ := χ.φ.surjective y; exact ⟨x, (hχ x).symm.trans hx⟩
  -- `E(p_n, x_n) = 0`
  have hE : ∀ᶠ n in 𝒰, 𝓕.conFun K β g (p n, ξ n) = 0 := by
    have hxU : ∀ᶠ n in 𝒰, ∀ c i, x n c i ∉ (𝓕.S.G c).𝒟.union := eventually_all.2 fun c => eventually_all.2 fun i => (hx c i).eventually (hU c i)
    filter_upwards [hm, hτ, hgerm, ht, hxU, hp.eventually hg, hval] with n a1 a2 a3 a4 a5 a6 a7
    refine conFun_move_pts hβ hA (GlueReg.of_mem (hr n)) (GlueReg.of_mem (hr' n)) a6.param (hO' n) a7 (hs' n) (ξ n) (fun z => ?_) (fun c => ?_) fun c => ?_
    · rw [a2.1 z]; exact ⟨a5 _ _, a1 _ ⟨z.1.2, hmem z⟩⟩
    · rw [a2.2 c]; exact a4 c
    · exact germ_congr (a2.2 c) (a3 c).2
  have hreg := g₀.regular 0 p₀ rfl
  rw [Nat.cast_zero, zero_add] at hreg
  have hinj := eventually_injective_partial (f := fun q : (𝓕.PSp N hB) 0 × (K.pts → E2) => 𝓕.conFun K β g q) hreg g₀.invertible.1
  have hlim : Tendsto (fun n => ((p n, ξ n), (p n, 𝓕.xiZero K))) 𝒰 (𝓝 ((p₀, 𝓕.xiZero K), (p₀, 𝓕.xiZero K))) :=
    (hp.prodMk_nhds hξ).prodMk_nhds (hp.prodMk_nhds tendsto_const_nhds)
  filter_upwards [hlim.eventually hinj, hE, hp.eventually hg, hτ, hgerm] with n b1 b2 b3 b4 b5
  have e1 : 𝓕.conFun K β g (p n, 𝓕.xiZero K) = 0 := (𝓕.conFun_eq_zero_iff K hβ hA b3.ident_inv b3.source).2 (hs n)
  have e2 : ξ n = 𝓕.xiZero K := congrArg Prod.snd (b1 rfl (b2.trans e1.symm))
  have e3 : ∀ c, x n c = Subtype.val := fun c => funext fun i => by
    by_cases h : (⟨c, i.1⟩ : (NodedSurface.sigma Y).S) ∈ K.pts
    · have h1 := b4.1 ⟨_, h⟩
      rw [e2, 𝓕.conPt_zero K] at h1
      exact h1.symm
    · exact hx1 h
  have e5 : ∀ c, movePar (𝓕.T.F c) (𝓕.parO (p n) c) (x n c) = (𝓕.T.F c).toDomainPar (𝓕.parO (p n) c) := fun c => by rw [e3 c, movePar_val]
  have e6 := b3.germAt.ident
  refine ⟨funext fun c => ?_, fun c y hy => ?_⟩
  · have h1 := (b5 c).1
    rw [e5 c, (e6 c).1] at h1
    exact h1.symm
  · exact germ_congr (R := fun y y' => (ψ n).φ (𝓕.T.pr (𝓕.parO (p n)) c y) = 𝓕.T.pr (𝓕.parO (p' n)) c y') (e5 c).symm (b5 c).2 y y ((e6 c).2 y hy)

end BuildingFamily

end SFT
