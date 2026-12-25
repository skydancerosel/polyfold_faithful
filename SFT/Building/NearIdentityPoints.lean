import SFT.Building.NearIdentity
import SFT.Building.GluedMember

/-!
# Isomorphisms of glued buildings close to the identity preserve the additional points

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Proposition 10.1; blueprint for the stable buildings, 11.1.

Let `Φ_n : Ψ(p_n) → Ψ(p'_n)` be isomorphisms of glued buildings with `p_n → p₀`, `p'_n → p₀`, which converge to the identity. The points `x_n = Φ_n⁻¹(Ξ)` are zeros of the constraint function,
`E(p_n, x_n) = 0`, since the constraints hold for `p'_n` and do not see the shifts of the floors. The constraints hold for `p_n`, so `E(p_n, Ξ) = 0`. As `D_x E(p₀, Ξ)` is invertible,
`E(p, ·)` is injective near `Ξ` for all `p` near `p₀`, and `x_n = Ξ` for large `n`.

* `eventually_injective_partial`: the local injectivity, uniformly in the parameter.
* `BuildingFamily.conFun_move`: `E(p_n, x_n) = 0`.
* **`BuildingFamily.eventually_parO_eq`**: for large `n`, `p_n` and `p'_n` have the same surface, and `Φ_n` is the identity on it.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface

/-- **Local injectivity in one variable, uniformly in the other**: if `f` is of class `C¹` at `(v₀, w₀)` and `D_w f(v₀, w₀)` is injective, then `f(v, w) = f(v, w')` implies `w = w'` for `v` near
`v₀` and `w`, `w'` near `w₀`. -/
theorem eventually_injective_partial {V W Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : V × W → Z} {q₀ : V × W} (h : ContDiffAt ℝ 1 f q₀) (hb : Injective (fderiv ℝ (fun w => f (q₀.1, w)) q₀.2)) :
    ∀ᶠ r in 𝓝 (q₀, q₀), r.1.1 = r.2.1 → f r.1 = f r.2 → r.1 = r.2 := by
  have h1 := h.hasStrictFDerivAt one_ne_zero
  have h2 : fderiv ℝ (fun w => f (q₀.1, w)) q₀.2 = (fderiv ℝ f q₀).comp (ContinuousLinearMap.inr ℝ V W) :=
    HasFDerivAt.fderiv (HasFDerivAt.comp q₀.2 (f := fun w => (q₀.1, w)) h1.hasFDerivAt (hasFDerivAt_prodMk_right q₀.1 q₀.2))
  rw [h2] at hb
  obtain ⟨K, hK, hA⟩ := ((fderiv ℝ f q₀).comp (ContinuousLinearMap.inr ℝ V W)).toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hb)
  have hK' : (0 : ℝ) < K := hK
  filter_upwards [h1.isLittleO.def (c := (2 * K : ℝ)⁻¹) (by positivity)] with r hr e1 e2
  have e3 : r.1 - r.2 = (0, r.1.2 - r.2.2) := Prod.ext (sub_eq_zero.2 e1) rfl
  have e4 : ‖r.1.2 - r.2.2‖ ≤ K * ‖fderiv ℝ f q₀ (r.1 - r.2)‖ := by
    have := hA.le_mul_dist (r.1.2 - r.2.2) 0
    rw [map_zero, dist_zero_right, dist_zero_right] at this
    rw [e3]; exact this
  rw [e2, sub_self, zero_sub, norm_neg, e3, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)] at hr
  rw [e3] at e4
  have e5 : ‖r.1.2 - r.2.2‖ ≤ ‖r.1.2 - r.2.2‖ / 2 := e4.trans ((mul_le_mul_of_nonneg_left hr hK'.le).trans (le_of_eq (by field_simp)))
  have e6 : ‖r.1.2 - r.2.2‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
  exact Prod.ext e1 (sub_eq_zero.1 (norm_eq_zero.1 e6))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {I : Type} [Fintype I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P F₀ : Set (NodedSurface.sigma Y).S}

namespace BuildingFamily

variable {𝓕 : BuildingFamily B P F₀} {A : Anchors B} {L : BaseLoops B N} {ℛ : RN N → RN N} {K : Constraints (E := E) 𝓕.𝔅 A L.emb ℛ} {β : ℝ → ℝ} {g : ∀ c, MovingGerm (𝓕.T.F c)}

/-- The glued map at the points off the discs. -/
theorem repVal_core (hβ : IsCutoff β) {p : (𝓕.PSp N hB) 0} (h : GlueReg p.1) (hO : ∀ c, 𝓕.famPar p c ∈ (𝓕.T.F c).O) {y : (NodedSurface.sigma Y).S} (hy : y.2 ∉ (𝓕.S.G y.1).𝒟.union)
    (hp : y ∉ B.punct) : repVal 𝓕.𝔅 L β p.1 y = tShift (gluedShift p.1.1 (flo hB y)) (mapOf δ 𝓕.𝔅 L hB p.1.2.2 y) := by
  have h1 : ∀ x, y.2 ∉ (𝓕.S.G y.1).𝒟.disk x 1 := fun x hx => hy (mem_union.2 ⟨x, disk_subset_cdisk _ _ hx⟩)
  exact (gval_proj (L := L) hβ h hO (mem_dom_of_not_mem h1)).symm.trans ((vecGlue_core hβ fun x _ => h1 x).trans (shiftedMap_apply 𝓕.𝔅 L p.1 hp))

theorem conMean_eq {q : (𝓕.PSp N hB) 0 × (K.pts → E2)} {i : Fin (B.top + 1)} {s l : ℝ} {w : (NodedSurface.sigma Y).S → ℝ} (hl : ((A.Υ i).card : ℝ)⁻¹ * ∑ υ ∈ A.Υ i, w υ = l)
    (h : ∀ υ ∈ A.Υ i, (𝓕.conVal K β q υ.1 ((g υ.1).inv (𝓕.conTau K q υ.1) ((𝓕.S.G υ.1).𝒟.proj ((𝓕.T.F υ.1).c .exponential ((g υ.1).μ (𝓕.conTau K q υ.1))) υ.2))).1 = w υ + s) :
    𝓕.conMean K β g q i = l + s := by
  have hc : ((A.Υ i).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 (A.nonempty _))
  rw [conMean, Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add, inv_mul_cancel_left₀ hc, hl]

/-- **`E(p, x) = 0` for the points `x = ψ⁻¹(Ξ)`**, if `ψ : Ψ(p) → Ψ(p')` is given by the germ `φ_{o,x}` and the constraints hold for `p'`. -/
theorem conFun_move (hβ : IsCutoff β) (hA : ∀ i, ∀ υ ∈ A.Υ i, υ.2 ∉ (𝓕.S.G υ.1).𝒟.union) {p p' : (𝓕.PSp N hB) 0} (h : GlueReg p.1) (h' : GlueReg p'.1)
    (hO : ∀ c, 𝓕.famPar p c ∈ (𝓕.T.F c).O) (hO' : ∀ c, 𝓕.famPar p' c ∈ (𝓕.T.F c).O) (S : StartIso 𝓕 𝓕 L L β β id p p') (hs : K.Sat L hB p'.1.2.2) (ξ : K.pts → E2)
    (hξ : ∀ z : K.pts, 𝓕.conPt K ξ z ∉ (𝓕.S.G z.1.1).𝒟.union ∧ S.ψ.φ (𝓕.T.pr (𝓕.parO p) z.1.1 (𝓕.conPt K ξ z)) = 𝓕.T.pr (𝓕.parO p') z.1.1 z.1.2)
    (hinv : ∀ c ζ, (g c).φ (𝓕.conTau K (p, ξ) c) ((g c).inv (𝓕.conTau K (p, ξ) c) ζ) = ζ)
    (hφ : ∀ c, ∀ y y', (g c).φ (𝓕.conTau K (p, ξ) c) ((𝓕.S.G c).𝒟.proj (𝓕.T.plumb (𝓕.parO p) c) y) =
      (𝓕.S.G c).𝒟.proj ((𝓕.T.F c).c .exponential ((g c).μ (𝓕.conTau K (p, ξ) c))) y' → S.ψ.φ (𝓕.T.pr (𝓕.parO p) c y) = 𝓕.T.pr (𝓕.parO p') c y') :
    𝓕.conFun K β g (p, ξ) = 0 := by
  obtain ⟨s, hval⟩ := S.val
  have hd : ∀ {c : I} {y : (Y c).S} (o : 𝓕.T.Par), y ∉ (𝓕.S.G c).𝒟.union → y ∈ (𝓕.S.G c).𝒟.dom (𝓕.T.plumb o c) := fun o hy =>
    mem_dom_of_not_mem fun x hx => hy (mem_union.2 ⟨x, disk_subset_cdisk _ _ hx⟩)
  -- the values at a point `y` which is mapped to a point `y'` of the core on the floor `i`
  have key : ∀ (c : I) (y y' : (Y c).S), y ∈ (𝓕.S.G c).𝒟.dom (𝓕.T.plumb (𝓕.parO p) c) → y' ∉ (𝓕.S.G c).𝒟.union → (⟨c, y'⟩ : (NodedSurface.sigma Y).S) ∉ B.punct →
      S.ψ.φ (𝓕.T.pr (𝓕.parO p) c y) = 𝓕.T.pr (𝓕.parO p') c y' →
      𝓕.gval L β p c ((𝓕.S.G c).𝒟.proj _ y) = ((mapOf δ 𝓕.𝔅 L hB p'.1.2.2 ⟨c, y'⟩).1 + (gluedShift p'.1.1 (flo hB ⟨c, y'⟩) - s (floorIndex p'.1.1 (B.floor ⟨c, y'⟩))),
        (mapOf δ 𝓕.𝔅 L hB p'.1.2.2 ⟨c, y'⟩).2) := fun c y y' hy hy' hp hψ => by
    have h1 := hval c y hy c y' (hd _ hy') hψ fun hn => hp ((S.punct c y hy c y' (hd _ hy') hψ).2 hn)
    rw [repVal_core hβ h' hO' (y := ⟨c, y'⟩) hy' hp, ← S.floor c y hy c y' (hd _ hy') hψ] at h1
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
    key z.1.1 _ z.1.2 (hd _ (hξ z).1) hz hzp (hξ z).2
  have k2 : 𝓕.conMean K β g (p, ξ) (flo hB z.1) = anchorLevel 𝓕.𝔅 L hB A p'.1.2.2 (flo hB z.1) + t := by
    refine conMean_eq (w := fun υ => (mapOf δ 𝓕.𝔅 L hB p'.1.2.2 υ).1) rfl fun υ hυ => ?_
    obtain ⟨y, hy, he⟩ := 𝓕.T.exists_rep (𝓕.parO p) υ.1
      ((g υ.1).inv (𝓕.conTau K (p, ξ) υ.1) ((𝓕.S.G υ.1).𝒟.proj ((𝓕.T.F υ.1).c .exponential ((g υ.1).μ (𝓕.conTau K (p, ξ) υ.1))) υ.2))
    have h1 := key υ.1 y υ.2 hy (hA _ υ hυ) (A.off _ υ hυ) (hφ υ.1 y υ.2 ((congrArg _ he).trans (hinv _ _)))
    have h2 : flo hB υ = flo hB z.1 := Fin.ext (A.floor _ υ hυ)
    have h3 : B.floor υ = B.floor z.1 := A.floor _ υ hυ
    refine (congrArg (fun ζ => (𝓕.gval L β p υ.1 ζ).1) he).symm.trans ((congrArg Prod.fst h1).trans ?_)
    change _ + (gluedShift _ (flo hB υ) - s (floorIndex _ (B.floor υ))) = _
    rw [h2, h3]
    rfl
  rw [conFun, k1, k2]
  exact ((K.type z.1).eqn_shift _ _ _).trans (((K.type z.1).sat_iff_eqn (hs z.1 z.2).1).1 (hs z.1 z.2))

theorem tendsto_parO (v₀ : (ZSp δ hB N) 0) : Tendsto (fun p : (𝓕.PSp N hB) 0 => 𝓕.parO p) (𝓝 (𝓕.pZero N hB v₀)) (𝓝 0) := tendsto_pi_nhds.2 fun c => by
  have h1 := 𝓕.tendsto_famPar (hB := hB) v₀ c
  refine tendsto_subtype_rng.2 (h1.congr' ?_)
  filter_upwards [h1.eventually ((𝓕.T.F c).isOpen_O.mem_nhds (𝓕.T.F c).zero_mem)] with p hp
  exact (optO_val (𝓕.T.F c) hp).symm

theorem eventually_famPar_mem (v₀ : (ZSp δ hB N) 0) : ∀ᶠ p in 𝓝 (𝓕.pZero N hB v₀), ∀ c, 𝓕.famPar p c ∈ (𝓕.T.F c).O := eventually_all.2 fun c =>
  (𝓕.tendsto_famPar (hB := hB) v₀ c).eventually ((𝓕.T.F c).isOpen_O.mem_nhds (𝓕.T.F c).zero_mem)

/-- A statement on the points `φ_t(y) = y'`, for two equal parameters `t`. -/
lemma germ_congr {c : I} {τ τ' : DomainPar (𝓕.T.F c).𝒟 (markedPieces B P c).marks} (h : τ = τ') {R : (Y c).S → (Y c).S → Prop}
    (hR : ∀ y y', (g c).φ τ' ((𝓕.T.F c).𝒟.proj (GluingProfile.exponential.par τ'.1) y) = (𝓕.T.F c).𝒟.proj ((𝓕.T.F c).c .exponential ((g c).μ τ')) y' → R y y') :
    ∀ y y', (g c).φ τ ((𝓕.T.F c).𝒟.proj (GluingProfile.exponential.par τ.1) y) = (𝓕.T.F c).𝒟.proj ((𝓕.T.F c).c .exponential ((g c).μ τ)) y' → R y y' := by
  subst h; exact hR

/-- **For large `n` the isomorphism `ψ_n` is the identity**: the two surfaces have the same parameters `(ã, v)`, and `ψ_n = Id`. -/
theorem eventually_parO_eq [∀ c, Fintype (markedPieces B P c).marks] {ι : Type} {𝒰 : Ultrafilter ι} (hβ : IsCutoff β) (hA : ∀ i, ∀ υ ∈ A.Υ i, υ.2 ∉ (𝓕.S.G υ.1).𝒟.union)
    (hα : ∀ c, (markedPieces B P c).Admissible) (hst : ∀ c, (markedPieces B P c).IsStable) (hKP : (K.pts : Set (NodedSurface.sigma Y).S) = P) {v₀ : (ZSp δ hB N) 0}
    (hg : ∀ᶠ p in 𝓝 (𝓕.pZero N hB v₀), 𝓕.GoodAt K β g p) {p p' : ι → (𝓕.PSp N hB) 0} (hp : Tendsto p 𝒰 (𝓝 (𝓕.pZero N hB v₀))) (hp' : Tendsto p' 𝒰 (𝓝 (𝓕.pZero N hB v₀)))
    (hr : ∀ n, (p n).1 ∈ glueDom hB) (hr' : ∀ n, (p' n).1 ∈ glueDom hB) (hs : ∀ n, K.Sat L hB (p n).1.2.2) (hs' : ∀ n, K.Sat L hB (p' n).1.2.2)
    (S : ∀ n, StartIso 𝓕 𝓕 L L β β id (p n) (p' n)) (hS : FamilySystem.TendsId 𝒰 fun n => (S n).ψ) :
    ∀ᶠ n in 𝒰, 𝓕.parO (p' n) = 𝓕.parO (p n) ∧ ∀ c, ∀ y ∈ (𝓕.S.G c).𝒟.dom (𝓕.T.plumb (𝓕.parO (p n)) c), (S n).ψ.φ (𝓕.T.pr (𝓕.parO (p n)) c y) = 𝓕.T.pr (𝓕.parO (p' n)) c y := by
  classical
  have ho : Tendsto (fun n => 𝓕.parO (p n)) 𝒰 (𝓝 0) := (tendsto_parO v₀).comp hp
  have hoc : ∀ c, Tendsto (fun n => 𝓕.parO (p n) c) 𝒰 (𝓝 0) := fun c => ((continuous_apply c).tendsto (0 : 𝓕.T.Par)).comp ho
  have hoff : ∀ c (i : (markedPieces B P c).marks), i.1 ∉ (𝓕.S.G c).𝒟.union := fun c i hi => Set.disjoint_left.1 (𝓕.T.F c).off_marks hi i.2
  have hU : ∀ c (i : (markedPieces B P c).marks), (𝓕.S.G c).𝒟.unionᶜ ∈ 𝓝 i.1 := fun c i => (isClosed_union (𝒟 := (𝓕.S.G c).𝒟)).isOpen_compl.mem_nhds (hoff c i)
  have hd : ∀ {c : I} {y : (Y c).S} (o : 𝓕.T.Par), y ∉ (𝓕.S.G c).𝒟.union → y ∈ (𝓕.S.G c).𝒟.dom (𝓕.T.plumb o c) := fun o hy =>
    mem_dom_of_not_mem fun x hx => hy (mem_union.2 ⟨x, disk_subset_cdisk _ _ hx⟩)
  -- the points which are mapped to the marked points
  choose q hq hψ using fun c (i : (markedPieces B P c).marks) => hS.bwd c i.1 (hoff c i) (fun _ => i.1) tendsto_const_nhds
  let x : ι → ∀ c, (markedPieces B P c).marks → (Y c).S := fun n c i => if (⟨c, i.1⟩ : (NodedSurface.sigma Y).S) ∈ K.pts then q c i n else i.1
  have hxq : ∀ {n c} {i : (markedPieces B P c).marks}, (⟨c, i.1⟩ : (NodedSurface.sigma Y).S) ∈ K.pts → x n c i = q c i n := fun h => if_pos h
  have hx1 : ∀ {n c} {i : (markedPieces B P c).marks}, (⟨c, i.1⟩ : (NodedSurface.sigma Y).S) ∉ K.pts → x n c i = i.1 := fun h => if_neg h
  have hx : ∀ c i, Tendsto (fun n => x n c i) 𝒰 (𝓝 i.1) := fun c i => by
    by_cases h : (⟨c, i.1⟩ : (NodedSurface.sigma Y).S) ∈ K.pts
    · simp only [hxq h]; exact hq c i
    · simp only [hx1 h]; exact tendsto_const_nhds
  have hm : ∀ᶠ n in 𝒰, ∀ c i, (S n).ψ.φ (𝓕.T.pr (𝓕.parO (p n)) c (x n c i)) = 𝓕.T.pr (𝓕.parO (p' n)) c i.1 := by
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
      filter_upwards [hψ c i, (hq c i).eventually hT, (hq c i).eventually (hU c i)] with n a1 a2 a3
      rw [hx1 h]
      have h1 : 𝓕.T.pr (𝓕.parO (p' n)) c i.1 ∈ multiMarks (𝓕.T.member (𝓕.parO (p' n))) l := ⟨i.1, hl, rfl⟩
      rw [← (S n).marks l hle] at h1
      obtain ⟨ζ, hζ, he⟩ := h1
      obtain rfl : ζ = 𝓕.T.pr (𝓕.parO (p n)) c (q c i n) := (S n).ψ.φ.injective (he.trans a1.symm)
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
  have hgerm := hS.eq_germ hα hst g ho hx hm
  have ht : ∀ᶠ n in 𝒰, ∀ c, (∀ ζ, (g c).inv (movePar (𝓕.T.F c) (𝓕.parO (p n) c) (x n c)) ((g c).φ (movePar (𝓕.T.F c) (𝓕.parO (p n) c) (x n c)) ζ) = ζ) ∧
      ∀ ζ, (g c).φ (movePar (𝓕.T.F c) (𝓕.parO (p n) c) (x n c)) ((g c).inv (movePar (𝓕.T.F c) (𝓕.parO (p n) c) (x n c)) ζ) = ζ := eventually_all.2 fun c => by
    have h1 : Tendsto (fun n => movePar (𝓕.T.F c) (𝓕.parO (p n) c) (x n c)) 𝒰 (𝓝 ((𝓕.T.F c).toDomainPar 0)) :=
      (continuousAt_movePar (𝓕.T.F c) (((𝓕.T.F c).smoothVia 0).continuousAt continuousAt_subtype_val)).tendsto.comp ((hoc c).prodMk_nhds (tendsto_pi_nhds.2 (hx c)))
    exact h1.eventually (g c).inv_apply
  -- `E(p_n, x_n) = 0`
  have hE : ∀ᶠ n in 𝒰, 𝓕.conFun K β g (p n, ξ n) = 0 := by
    have hxU : ∀ᶠ n in 𝒰, ∀ c i, x n c i ∉ (𝓕.S.G c).𝒟.union := eventually_all.2 fun c => eventually_all.2 fun i => (hx c i).eventually (hU c i)
    filter_upwards [hm, hτ, hgerm, ht, hxU, hp.eventually (eventually_famPar_mem v₀), hp'.eventually (eventually_famPar_mem v₀)] with n a1 a2 a3 a4 a5 a6 a7
    refine conFun_move hβ hA (GlueReg.of_mem (hr n)) (GlueReg.of_mem (hr' n)) a6 a7 (S n) (hs' n) (ξ n) (fun z => ?_) (fun c => ?_) fun c => ?_
    · rw [a2.1 z]; exact ⟨a5 _ _, a1 _ ⟨z.1.2, hmem z⟩⟩
    · rw [a2.2 c]; exact (a4 c).2
    · exact germ_congr (a2.2 c) (a3 c).2
  have g₀ := hg.self_of_nhds
  have hreg := g₀.regular 0 (𝓕.pZero N hB v₀) rfl
  rw [Nat.cast_zero, zero_add] at hreg
  have hinj := eventually_injective_partial (f := fun q : (𝓕.PSp N hB) 0 × (K.pts → E2) => 𝓕.conFun K β g q) hreg g₀.invertible.1
  have hlim : Tendsto (fun n => ((p n, ξ n), (p n, 𝓕.xiZero K))) 𝒰 (𝓝 ((𝓕.pZero N hB v₀, 𝓕.xiZero K), (𝓕.pZero N hB v₀, 𝓕.xiZero K))) :=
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
  have e4 : ∀ c, 𝓕.parO (p n) c = ⟨_, b3.param c⟩ := fun c => optO_eq _ (b3.param c)
  have e5 : ∀ c, movePar (𝓕.T.F c) (𝓕.parO (p n) c) (x n c) = (𝓕.T.F c).toDomainPar (𝓕.parO (p n) c) := fun c => by rw [e3 c, movePar_val]
  have e6 : ∀ c, (g c).μ ((𝓕.T.F c).toDomainPar (𝓕.parO (p n) c)) = 𝓕.parO (p n) c ∧ ∀ y ∈ (𝓕.T.F c).𝒟.dom ((𝓕.T.F c).c .exponential (𝓕.parO (p n) c)),
      (g c).φ ((𝓕.T.F c).toDomainPar (𝓕.parO (p n) c)) ((𝓕.T.F c).𝒟.proj ((𝓕.T.F c).c .exponential (𝓕.parO (p n) c)) y) =
        (𝓕.T.F c).𝒟.proj ((𝓕.T.F c).c .exponential ((g c).μ ((𝓕.T.F c).toDomainPar (𝓕.parO (p n) c)))) y := fun c => by rw [e4 c]; exact b3.ident c
  refine ⟨funext fun c => ?_, fun c y hy => ?_⟩
  · have h1 := (b5 c).1
    rw [e5 c, (e6 c).1] at h1
    exact h1.symm
  · exact germ_congr (R := fun y y' => (S n).ψ.φ (𝓕.T.pr (𝓕.parO (p n)) c y) = 𝓕.T.pr (𝓕.parO (p' n)) c y') (e5 c).symm (b5 c).2 y y ((e6 c).2 y hy)

end BuildingFamily

end SFT
