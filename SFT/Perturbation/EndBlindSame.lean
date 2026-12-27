import SFT.Perturbation.EndDepth
import SFT.Building.TransitionMember
import SFT.Building.CoreSmoothUnique

/-!
# Germs of transitions do not see the maps near the free punctures

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 10 and §18.1.

Let `p`, `q` be points of a chart such that `Ψ(p)` and `Ψ(q)` have the same domain, by `[y] ↦ [y]`, and agree off a small neighbourhood of the free punctures. Let `Φ_p : Ψ(p) → Ψ'(f(p))` be the germ of transitions into a second chart through one transition.
The parameters of the surface of `f(p)` and the isomorphism `φ_p` of the surfaces depend on the parameters `(ã, v)` of `p` and on the values of the map at finitely many points which are not punctures. So `f(p)` and `f(q)` have the same domain, and `Φ_q ∘ Φ_p⁻¹` is `[y'] ↦ [y']`.

* `ChartData.AgreesOff.parO_eq`: `p` and `q` have the same parameters `(ã, v)`.
* **`ChartData.exists_x_eq`**: the moved points of `MovedPoints.lean` satisfy `x(q) = x(p)`.
* `ChartData.SameOff`, **`ChartData.exists_smoothGerm_sameOff`**: the statement for the germ of transitions.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

namespace ChartData

variable {X X' : ChartData δ}

/-! ## 1. Points of one chart with the same domain -/

/-- **Points with the same domain have the same parameters** `(ã, v)`: an isomorphism `[y] ↦ [y]` of the surfaces of the family is the identity of the parameters. -/
theorem AgreesOff.parO_eq {S : Set X.Srf.S} {p q : X.O} (h : AgreesOff S p q) : X.𝓕.parO q.1 = X.𝓕.parO p.1 := by
  obtain ⟨h1, e, h2, -⟩ := h
  obtain ⟨u, hu⟩ := BuildingFamily.exists_memberIso (glueReg p.2) (goodAt p.2).param
  obtain ⟨u', hu'⟩ := BuildingFamily.exists_memberIso (glueReg q.2) (goodAt q.2).param
  have k1 : ∀ c, ∀ y ∈ (X.disks c).dom (X.𝓕.T.plumb (X.𝓕.parO p.1) c), u'.φ (e.φ (u.symm.φ (X.𝓕.T.pr (X.𝓕.parO p.1) c y))) = X.𝓕.T.pr (X.𝓕.parO q.1) c y := fun c y hy => by
    rw [← hu c y, u.symm_φ_apply]
    exact (congrArg u'.φ (h2 _ ((mem_dom_piece p.2).2 hy))).trans (hu' c y)
  let ψ : MultiIso (X.𝓕.T.member (X.𝓕.parO p.1)) (X.𝓕.T.member (X.𝓕.parO q.1)) := ⟨(u.symm.trans e).trans u', fun l => by
    rw [X.𝓕.T.multiMarks_member, X.𝓕.T.multiMarks_member]
    refine (image_image _ _ _).trans (image_congr fun z hz => k1 z.1 z.2 (X.𝓕.T.marks_dom _ _ (mem_iUnion.2 ⟨l, hz⟩)))⟩
  obtain ⟨g, g1, g2⟩ := X.𝓕.T.exists_eq_canon ψ
  have hg : g = 1 := ParamSystem.eq_of_eqOn_core (S := X.𝓕.S) fun c y hy => by
    have hyd : ∀ o : X.𝓕.T.Par, y ∈ (X.disks c).dom (X.𝓕.T.plumb o c) := fun o => mem_dom_of_not_mem fun x hx => hy (mem_union.2 ⟨x, disk_subset_cdisk _ _ hx⟩)
    obtain ⟨⟨c', y'⟩, hq⟩ : ∃ z, g.app c y = z := ⟨_, rfl⟩
    have h3 := (g2 c y (hyd _) c' y' hq).symm.trans (k1 c y (hyd _))
    obtain rfl : c' = c := congrArg Sigma.fst h3
    have h4 : g.perm c' = c' := g.perm_eq hq
    have h5 : (g.pieceTo h4).φ y = y' := sigma_mk_injective (β := fun c => (X.Y c).S) ((g.app_eq_pieceTo h4 y).symm.trans hq)
    rw [hq]
    refine congrArg (Sigma.mk c') (FamilySystem.pr_inj (X.𝓕.parO q.1) hy (mem_dom_of_not_mem fun x hx => ?_) h3.symm).symm
    rw [← h5] at hx
    have h6 : (g.pieceTo h4).φ y ∈ (X.𝓕.S.G c').𝒟.union := mem_union.2 ⟨x, disk_subset_cdisk _ _ hx⟩
    rw [← X.𝓕.S.mapsDisks (g.pieceTo h4)] at h6
    obtain ⟨y₁, h7, h8⟩ := h6
    exact hy ((g.pieceTo h4).φ.injective h8 ▸ h7)
  rw [g1, hg, one_smul]

theorem AgreesOff.famPar_eq {S : Set X.Srf.S} {p q : X.O} (h : AgreesOff S p q) : X.𝓕.famPar q.1 = X.𝓕.famPar p.1 := funext fun c => by
  have h1 := congrArg Subtype.val (congrFun h.parO_eq c)
  rwa [BuildingFamily.parO, BuildingFamily.parO, optO_val _ ((goodAt q.2).param c), optO_val _ ((goodAt p.2).param c)] at h1

/-- **The maps at points which agree off `S`**: the values of the glued maps at the points off `S` agree up to a shift on every floor. -/
theorem AgreesOff.exists_shift {S : Set X.Srf.S} {p q : X.O} (h : AgreesOff S p q) : ∃ s : ℕ → ℝ, ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1.1), y ∉ X.B.punct → y ∉ S →
    repVal X.𝓕.𝔅 X.L X.β q.1.1 y = ((repVal X.𝓕.𝔅 X.L X.β p.1.1 y).1 + s (floorIndex p.1.1.1 (X.B.floor y)), (repVal X.𝓕.𝔅 X.L X.β p.1.1 y).2) := by
  obtain ⟨h1, e, h2, h3⟩ := h
  obtain ⟨s, hs⟩ := h3.comm_a
  refine ⟨s, fun y hy hyp hyS => ?_⟩
  have hy' : y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar q.1.1) := h1 ▸ hy
  have p1 : pr p.1 y ∉ (glued p.1 p.2).data.punct := ((isShape_withAngles X.𝓕.𝔅 p.1.1.2.2).proj_mem_glue_punct (X.𝓕.agrees_parO p.1) (admissible_withAngles (mem_glueDom p.2)) (X.𝓕.𝔅.free_subset_core _) hy).not.2 hyp
  have p2 : pr q.1 y ∉ (glued q.1 q.2).data.punct := ((isShape_withAngles X.𝓕.𝔅 q.1.1.2.2).proj_mem_glue_punct (X.𝓕.agrees_parO q.1) (admissible_withAngles (mem_glueDom q.2)) (X.𝓕.𝔅.free_subset_core _) hy').not.2 hyp
  have p3 : pr p.1 y ∉ deep p.1 S := fun h => hyS (h y hy rfl)
  have k3 : glueMap X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO p.1) p.1.1 (pr p.1 y) = repVal X.𝓕.𝔅 X.L X.β p.1.1 y := glueMap_proj X.𝓕.𝔅 X.L (X.𝓕.agrees_parO p.1) X.hβ p.1.1 hy
  have k4 : glueMap X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO q.1) q.1.1 (pr q.1 y) = repVal X.𝓕.𝔅 X.L X.β q.1.1 y := glueMap_proj X.𝓕.𝔅 X.L (X.𝓕.agrees_parO q.1) X.hβ q.1.1 hy'
  have k5 := h3.comm_u _ p1 p3
  have k6 := hs _ p1 p3
  rw [h2 y hy] at k5 k6
  have k7 := emb_glueQ (X.𝓕.agrees_parO p.1) (mem_range p.2 _ p1)
  have k8 := emb_glueQ (X.𝓕.agrees_parO q.1) (mem_range q.2 _ p2)
  refine Prod.ext ?_ ?_
  · refine (congrArg Prod.fst k4).symm.trans (k6.trans ?_)
    exact congrArg₂ (fun (a : ℝ) i => a + s i) (congrArg Prod.fst k3) (glueBuilding_floor (X.𝓕.agrees_parO p.1) (mem_glueDom p.2) hy)
  · change _ = (repVal X.𝓕.𝔅 X.L X.β p.1.1 y).2
    exact (congrArg Prod.snd k4).symm.trans (k8.symm.trans ((congrArg X.L.emb k5).trans (k7.trans (congrArg Prod.snd k3))))

/-! ## 2. The moved points -/

section Moved

open BuildingFamily

variable [∀ c, Fintype (markedPieces X'.B X'.P c).marks] {p₀ : X.Sp 0} {p₀' : X'.Sp 0} {Θ : RN X.N → RN X'.N}
  {S : StartIso X.𝓕 X'.𝓕 X.L X'.L X.β X'.β Θ p₀ p₀'} {D : MoveData S}

theorem AgreesOff.w_eq {W : Set X.Srf.S} {p q : X.O} (h : AgreesOff W p q) (ξ : X'.K.pts → E2) (c : X.I) : D.w X'.K (q.1, ξ) c = D.w X'.K (p.1, ξ) c :=
  Prod.ext (congrFun h.famPar_eq c) rfl

/-- **The function `E'(p, ξ)` does not see the maps on `W`**, if the points `x_z` and `φ_{p,x}⁻¹(υ)` lie off `W`. -/
theorem AgreesOff.fn_eq {Φ : ∀ υ : X'.Srf.S, D.WSp (preC D.e υ) → (X.Y (preC D.e υ)).S} {W : Set X.Srf.S} {p q : X.O} (h : AgreesOff W p q) {ξ : X'.K.pts → E2}
    (hr : D.IsReg X'.K X'.pts_subset (A' := X'.A) Φ (p.1, ξ)) (hr' : D.IsReg X'.K X'.pts_subset (A' := X'.A) Φ (q.1, ξ)) (h1 : ∀ z, (⟨_, D.pt X'.K X'.pts_subset ξ z⟩ : X.Srf.S) ∉ W)
    (h2 : ∀ i, ∀ υ ∈ X'.A.Υ i, (⟨_, Φ υ (D.w X'.K (p.1, ξ) _)⟩ : X.Srf.S) ∉ W) : D.fn X'.K X'.pts_subset (q.1, ξ) = D.fn X'.K X'.pts_subset (p.1, ξ) := by
  obtain ⟨s, hs⟩ := h.exists_shift
  rw [hr.fn_eq D X'.pts_subset X.hβ, hr'.fn_eq D X'.pts_subset X.hβ]
  funext z
  have hsz := hs _ ((mem_dom_piece p.2).2 (hr.dom z)) (fun h => hr.off z (Or.inl h)) (h1 z)
  have hsυ : ∀ υ ∈ X'.A.Υ (flo X'.hB z.1), _ := fun υ hυ => hs _ ((mem_dom_piece p.2).2 (hr.lift_dom _ υ hυ)) (fun h => hr.lift_off _ υ hυ (Or.inl h)) (h2 _ υ hυ)
  have hc : ((X'.A.Υ (flo X'.hB z.1)).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 (X'.A.nonempty _))
  set i₀ := floorIndex p.1.1.1 (X.B.floor ⟨_, D.yz X'.K X'.pts_subset z⟩) with hi₀
  set k : ℝ := s i₀ + gluedShift p.1.1.1 (D.fz X'.pts_subset z) - gluedShift q.1.1.1 (D.fz X'.pts_subset z) with hk
  have e1 : tShift (-gluedShift q.1.1.1 (D.fz X'.pts_subset z)) (repVal X.𝓕.𝔅 X.L X.β q.1.1 ⟨_, D.pt X'.K X'.pts_subset ξ z⟩) =
      ((tShift (-gluedShift p.1.1.1 (D.fz X'.pts_subset z)) (repVal X.𝓕.𝔅 X.L X.β p.1.1 ⟨_, D.pt X'.K X'.pts_subset ξ z⟩)).1 + k,
        (tShift (-gluedShift p.1.1.1 (D.fz X'.pts_subset z)) (repVal X.𝓕.𝔅 X.L X.β p.1.1 ⟨_, D.pt X'.K X'.pts_subset ξ z⟩)).2) := by
    rw [hsz, hr.floor z]
    refine Prod.ext ?_ rfl
    simp only [tShift]
    rw [hk]; ring
  have e2 : ∀ υ ∈ X'.A.Υ (flo X'.hB z.1), (tShift (-gluedShift q.1.1.1 (D.fz X'.pts_subset z)) (repVal X.𝓕.𝔅 X.L X.β q.1.1 ⟨_, Φ υ (D.w X'.K (q.1, ξ) _)⟩)).1 =
      (tShift (-gluedShift p.1.1.1 (D.fz X'.pts_subset z)) (repVal X.𝓕.𝔅 X.L X.β p.1.1 ⟨_, Φ υ (D.w X'.K (p.1, ξ) _)⟩)).1 + k := fun υ hυ => by
    rw [h.w_eq, hsυ υ hυ, ← hr.lift_floor z υ hυ]
    simp only [tShift]
    rw [hk]; ring
  change (X'.K.type z.1).eqn _ _ = (X'.K.type z.1).eqn _ _
  rw [e1, Finset.sum_congr rfl e2, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add, inv_mul_cancel_left₀ hc]
  exact (X'.K.type z.1).eqn_shift (_, _) _ _

/-- **The moved points `x(p)` do not see the maps near the free punctures.** -/
theorem exists_x_eq (M : MovedPoints D X'.K X'.pts_subset) (hΘ : ContDiff ℝ ∞ Θ) (hp : p₀ ∈ X.O) (hp' : p₀' ∈ X'.O) : ∃ W : Set X.Srf.S, IsOpen W ∧ X.B.neg ∪ X.B.pos ⊆ W ∧
    ∃ N : Set (X.Sp 0), IsOpen N ∧ p₀ ∈ N ∧ N ⊆ M.U ∧ ∀ p q : X.O, p.1 ∈ N → q.1 ∈ N → AgreesOff W p q → M.x q.1 = M.x p.1 := by
  obtain ⟨Φ, hΦ⟩ := D.exists_isLift (A' := X'.A) X'.anchor_off
  have hO := (goodAt hp).param
  have hs := D.src_yz X'.pts_subset X'.hβ (glueReg hp') (goodAt hp')
  have hreg := D.eventually_isReg X'.pts_subset X.hβ hΘ (glueReg hp) hO hΦ hs
  have hr₀ := hreg.self_of_nhds
  have hw := D.tendsto_w X'.K X'.pts_subset (glueReg hp).mem hO
  have hmk : ∀ c : X.I, Continuous fun y : (X.Y c).S => (⟨c, y⟩ : X.Srf.S) := fun c => continuous_sigmaMk (σ := fun c => (X.Y c).S)
  -- the points which are used
  let F₁ : Set X.Srf.S := range fun z => ⟨_, D.pt X'.K X'.pts_subset (D.xi0 X'.K X'.pts_subset) z⟩
  let F₂ : Set X.Srf.S := ⋃ i, (fun υ => (⟨_, Φ υ (D.w X'.K (p₀, D.xi0 X'.K X'.pts_subset) _)⟩ : X.Srf.S)) '' (X'.A.Υ i : Set X'.Srf.S)
  have hF : (F₁ ∪ F₂).Finite := (finite_range _).union (finite_iUnion fun i => (X'.A.Υ i).finite_toSet.image _)
  have hfree : (X.B.neg ∪ X.B.pos).Finite := X.hB.finite_neg.union X.hB.finite_pos
  have hpunct : X.B.neg ∪ X.B.pos ⊆ X.B.punct := fun x hx => hx.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inl (Or.inl h)
  have hdis : Disjoint (X.B.neg ∪ X.B.pos) (F₁ ∪ F₂) := Set.disjoint_right.2 fun x hx hx' => by
    rcases hx with ⟨z, rfl⟩ | hx
    · exact hr₀.off z (Or.inl (hpunct hx'))
    · obtain ⟨i, υ, hυ, rfl⟩ := mem_iUnion.1 hx
      exact hr₀.lift_off i υ hυ (Or.inl (hpunct hx'))
  obtain ⟨W, W₁, w1, w2, w3, w4, w5⟩ := SeparatedNhds.of_isCompact_isCompact hfree.isCompact hF.isCompact hdis
  have e1 : ∀ᶠ r in 𝓝 (p₀, D.xi0 X'.K X'.pts_subset), ∀ z, (⟨_, D.pt X'.K X'.pts_subset r.2 z⟩ : X.Srf.S) ∈ W₁ := eventually_all.2 fun z =>
    (((hmk _).tendsto _).comp (D.tendsto_pt X'.pts_subset z)).eventually (w2.mem_nhds (by rw [← D.pt_xi0 X'.K X'.pts_subset z]; exact w4 (Or.inl ⟨z, rfl⟩)))
  have e2 : ∀ᶠ r in 𝓝 (p₀, D.xi0 X'.K X'.pts_subset), ∀ i, ∀ υ ∈ X'.A.Υ i, (⟨_, Φ υ (D.w X'.K r _)⟩ : X.Srf.S) ∈ W₁ := eventually_all.2 fun i => (Finset.eventually_all _).2 fun υ hυ => by
    have h1 := (((hmk _).tendsto _).comp ((hΦ.smooth i υ hυ).self_of_nhds.continuousAt.tendsto.comp (hw (preC D.e υ))))
    refine h1.eventually (w2.mem_nhds ?_)
    rw [← D.w_base X'.K X'.pts_subset hO]
    exact w4 (Or.inr (mem_iUnion.2 ⟨i, υ, hυ, rfl⟩))
  obtain ⟨A, V, hA, hpA, hV, hξV, hAV⟩ := mem_nhds_prod_iff'.1 (hreg.and (e1.and e2))
  have hx : ContinuousAt M.x p₀ := ((M.contDiffOn 0).continuousOn p₀ M.mem_U).continuousAt (M.isOpen_U.mem_nhds M.mem_U)
  obtain ⟨N, n1, n2, n3⟩ := _root_.mem_nhds_iff.1 ((hx.eventually (hV.mem_nhds (M.start.symm ▸ hξV))).and ((hA.eventually_mem hpA).and (M.isOpen_U.eventually_mem M.mem_U)))
  refine ⟨W, w1, w3, N, n2, n3, fun p hp => (n1 hp).2.2, fun p q hpN hqN h => ?_⟩
  obtain ⟨a1, a2, a3⟩ := n1 hpN
  obtain ⟨b1, b2, b3⟩ := n1 hqN
  have k1 := hAV (mk_mem_prod a2 b1)
  have k2 := hAV (mk_mem_prod b2 b1)
  refine (M.zero_iff p.1 a3 _ (M.mem_V _ b3)).1 ?_
  rw [← h.fn_eq k1.1 k2.1 (fun z hz => Set.disjoint_left.1 w5 hz (k1.2.1 z)) fun i υ hυ hz => Set.disjoint_left.1 w5 hz (k1.2.2 i υ hυ)]
  exact (M.zero_iff q.1 b3 _ (M.mem_V _ b3)).2 rfl

end Moved

/-! ## 3. The germ of transitions -/

variable {hX : X.IsFull} {hX' : X'.IsFull}

/-- The germ of transitions of a family of isomorphisms as in 12.1, with its values. -/
theorem exists_smoothGerm_of_family {h : (X.uniformizer hX).Trans (X'.uniformizer hX')} {N : Set (X.Sp 0)} {f : X.Sp 0 → X'.Sp 0} {P : Type} [i1 : NormedAddCommGroup P] [i2 : NormedSpace ℝ P] [i3 : FiniteDimensional ℝ P]
    {θ : X.Sp 0 → P} (hN : IsOpen N) (hpN : (trSrc h).down.1 ∈ N) (hf : IsScSmooth (N ∩ {p | ∀ m, 0 ≤ p.1.1 m}) f) (hθ : IsScSmooth (F := ScBanach.const P) (N ∩ {p | ∀ m, 0 ≤ p.1.1 m}) θ)
    (hf0 : f (trSrc h).down.1 = (trTgt h).down.1) (hfO : ∀ p ∈ X.O ∩ N, f p ∈ X'.O) (F : ∀ p : ↥(X.O ∩ N), Building.Iso (glued p.1 p.2.1) (glued (f p.1) (hfO p.1 p.2)))
    (hF0 : ∀ p : ↥(X.O ∩ N), p.1 = (trSrc h).down.1 → ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar (trSrc h).down.1.1), ∀ y' ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar (trTgt h).down.1.1),
      (trIso h).φ.φ (pr (trSrc h).down.1 y) = pr (trTgt h).down.1 y' → (F p).φ.φ (pr p.1 y) = pr (f p.1) y')
    (hiso : ∀ p : ↥(X.O ∩ N), SmoothFamilyAt (fun p : ↥(X.O ∩ N) => θ p.1) (fun p => p.1) (fun p => f p.1) (fun p y y' => (F p).φ.φ (pr p.1 y) = pr (f p.1) y') p) :
    ∃ Φ : X.Space → (X.uniformizer hX).Trans (X'.uniformizer hX'), Φ h.src = h ∧ IsSmoothGerm hX hX' Φ {x | x.down.1 ∈ N} ∧
      ∀ x : X.Space, ∀ hx : x.down.1 ∈ N, trSrc (Φ x) = x ∧ (trTgt (Φ x)).down.1 = f x.down.1 ∧ ∀ y y', (F ⟨x.down.1, x.down.2, hx⟩).φ.φ (pr x.down.1 y) = pr (f x.down.1) y' → trRel (Φ x) y y' := by
  classical
  let S : Set X.Space := {x | x.down.1 ∈ N}
  have hv := X.isInducing_val.continuous
  have hS : IsOpen S := hN.preimage hv
  let pt : ∀ x ∈ S, ↥(X.O ∩ N) := fun x hx => ⟨x.down.1, x.down.2, hx⟩
  let b : ∀ x ∈ S, (X.uniformizer hX).Trans (X'.uniformizer hX') := fun x hx =>
    ⟨x, (⟨_, _, F (pt x hx)⟩, name x.down.1, name (f x.down.1)), (ULift.up ⟨f x.down.1, hfO _ ⟨x.down.2, hx⟩⟩ : X'.Space), rfl, rfl⟩
  let Φ : X.Space → (X.uniformizer hX).Trans (X'.uniformizer hX') := fun x => if hx : x ∈ S then b x hx else h
  have hΦ : ∀ x (hx : x ∈ S), Φ x = b x hx := fun x hx => dif_pos hx
  refine ⟨Φ, ?_, ?_, fun x hx => by rw [hΦ x hx]; exact ⟨rfl, rfl, fun _ _ h => h⟩⟩
  · -- the value at the source of `h`
    refine (hΦ (trSrc h) hpN).trans (trans_ext (b := h) (b' := b (trSrc h) hpN) rfl ?_ fun y hy y' h1 => ?_).symm
    · exact ULift.ext _ _ (Subtype.ext hf0.symm)
    · obtain ⟨y₁, hy₁, h2⟩ := exists_pr (trTgt h).down.1 (pr (trTgt h).down.1 y')
      have h3 := hF0 (pt _ hpN) rfl y hy y₁ hy₁ (h1.trans h2.symm)
      have key : ∀ {r r' : X'.Sp 0} (_ : r' = r) {z z'}, pr r z = pr r z' → pr r' z = pr r' z' := by rintro r _ rfl z z' h; exact h
      exact h3.trans (key hf0 h2)
  · intro x hx
    refine ⟨N, hN, hx, ⟨f, hf, fun y hy _ => by rw [hΦ y hy]⟩, P, i1, i2, i3, θ, hθ, fun y hy _ => ?_⟩
    let y₀ : ↥(X.O ∩ N) := pt y hy
    let r : X.Space → ↥(X.O ∩ N) := fun z => if hz : z ∈ S then pt z hz else y₀
    have hr : ∀ z (hz : z ∈ S), r z = pt z hz := fun z hz => dif_pos hz
    have hrc : ContinuousAt r y := by
      refine IsInducing.subtypeVal.continuousAt_iff.2 (hv.continuousAt.congr ?_)
      filter_upwards [hS.mem_nhds hy] with z hz
      change z.down.1 = (r z).1
      rw [hr z hz]
    have h1 : SmoothFamilyAt (fun z => θ (r z).1) (fun z => (r z).1) (fun z => f (r z).1) (isoRel (hp := fun z => (r z).2.1) (hp' := fun z => hfO _ (r z).2) fun z => F (r z)) y :=
      SmoothFamilyAt.comp_map (θ := fun p : ↥(X.O ∩ N) => θ p.1) (p := fun p => p.1) (p' := fun p => f p.1) (R := isoRel (hp := fun p => p.2.1) (hp' := fun p => hfO _ p.2) F) (r := r) (t₁ := y)
        (hiso _) hrc
    refine (h1.congr (Φ₁ := fun z => trIso (Φ z)) ?_).congr_param ?_
    · filter_upwards [hS.mem_nhds hy] with z hz
      have k : ∀ (w : ↥(X.O ∩ N)) (_ : r z = w) (b₁ : (X.uniformizer hX).Trans (X'.uniformizer hX')) (_ : (trSrc b₁).down.1 = w.1) (_ : (trTgt b₁).down.1 = f w.1)
          (_ : ∀ y y', (F w).φ.φ (pr w.1 y) = pr (f w.1) y' → trRel b₁ y y'),
          (trSrc b₁).down.1 = (r z).1 ∧ (trTgt b₁).down.1 = f (r z).1 ∧ ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar (r z).1.1), ∀ y', (F (r z)).φ.φ (pr (r z).1 y) = pr (f (r z).1) y' → trRel b₁ y y' := by
        rintro _ rfl b₁ k1 k2 k3; exact ⟨k1, k2, fun y _ y' => k3 y y'⟩
      exact k _ (hr z hz) (Φ z) (by rw [hΦ z hz]) (by rw [hΦ z hz]) (by rw [hΦ z hz]; exact fun _ _ h => h)
    · filter_upwards [hS.mem_nhds hy] with z hz
      rw [hr z hz]

/-- **Two transitions which are given by the same map of the domains near the free punctures**: if the sources have the same domain, by `e : [y] ↦ [y]`, and agree off a subset of `W`, then the targets have the same domain, and `Φ' ∘ e ∘ Φ⁻¹` is `[y'] ↦ [y']`. -/
def SameOff (W : Set X.Srf.S) (b b' : (X.uniformizer hX).Trans (X'.uniformizer hX')) : Prop := AgreesOff W (trSrc b).down (trSrc b').down →
  MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar (trTgt b).down.1.1) = MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar (trTgt b').down.1.1) ∧
  ∀ e : (glued (trSrc b).down.1 (trSrc b).down.2).dom.Iso (glued (trSrc b').down.1 (trSrc b').down.2).dom, (∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar (trSrc b).down.1.1), e.φ (pr (trSrc b).down.1 y) = pr (trSrc b').down.1 y) →
    ∀ y', (trIso b').φ.φ (e.φ ((trIso b).symm.φ.φ (pr (trTgt b).down.1 y'))) = pr (trTgt b').down.1 y'

/-- **The germ of transitions through `h` does not see the maps near the free punctures.** -/
theorem exists_smoothGerm_sameOff [CompactSpace Q] (h : (X.uniformizer hX).Trans (X'.uniformizer hX')) :
    ∃ (S : Set X.Space) (Φ : X.Space → (X.uniformizer hX).Trans (X'.uniformizer hX')) (W : Set X.Srf.S), IsOpen S ∧ trSrc h ∈ S ∧ Φ h.src = h ∧ (∀ x ∈ S, trSrc (Φ x) = x) ∧ IsSmoothGerm hX hX' Φ S ∧
      IsOpen W ∧ X.B.neg ∪ X.B.pos ⊆ W ∧ ∀ x ∈ S, ∀ y ∈ S, SameOff W (Φ x) (Φ y) := by
  let _ : ∀ c, Fintype (markedPieces X'.B X'.P c).marks := fun c => Fintype.ofFinite _
  have hp := (trSrc h).down.2
  have hp' := (trTgt h).down.2
  obtain ⟨Θ, S, D, h1, h2, hS, M, ⟨T⟩⟩ := exists_movedPoints_heights hp hp' (trIso h)
  obtain ⟨O, f, h4⟩ := X'.hasTransitionMap X.𝓕 X.L X.hβ (mem_glueDom hp) (goodAt hp).param (isBuilding hp) (mem_range hp) hp' (trIso h) h1 h2 hS T
  obtain ⟨W, w1, w2, N', n1', n2', n3', hW⟩ := exists_x_eq M h1 hp hp'
  obtain ⟨N₀, m1, m2, m3, n4⟩ := h4.exists_iso X.hβ h2 (mem_glueDom hp)
  have n5 : ∀ p : ↥(X.O ∩ (N₀ ∩ N')), ∃ (hq : f p.1 ∈ X'.O) (Ψ : Building.Iso (glued p.1 p.2.1) (glued (f p.1) hq)), ∀ c y q, Ψ.φ.φ (X.pr p.1 ⟨c, y⟩) = X'.pr (f p.1) ⟨D.e c, q⟩ ↔
      (D.g c).inv (D.tau X'.K (p.1, M.x p.1) c) (M.tgtPr p.1 c q) = (X.𝓕.S.G c).𝒟.proj (X.𝓕.T.plumb (X.𝓕.parO p.1) c) y := fun p =>
    n4 p.1 p.2.2.1 (r_nonneg p.2.1) (isBuilding p.2.1) (mem_range p.2.1)
  choose hf F hF using n5
  have hNo : IsOpen (N₀ ∩ N') := m1.inter n1'
  obtain ⟨Φ, a1, a2, a3⟩ := exists_smoothGerm_of_family (h := h) (P := ∀ c, D.WSp c) (θ := M.theta) hNo ⟨m2, n2'⟩ (h4.smooth.of_subset (isScDomain_quad hNo) (inter_subset_inter_left _ (inter_subset_left.trans m3)))
    (M.isScSmooth_theta.of_subset (isScDomain_quad hNo) (inter_subset_left.trans (inter_subset_right.trans n3'))) h4.start (fun p hpN => hf ⟨p, hpN⟩) F (by
      rintro ⟨p, k1, k2⟩ rfl ⟨c, y⟩ hy ⟨c', y'⟩ hy' h3
      have k4 := (hS _ _ _ _).1 h3
      obtain rfl : D.e c = c' := congrArg Sigma.fst ((D.eq c _).symm.trans k4)
      refine (hF ⟨_, k1, k2⟩ c y y').2 ?_
      have k5 := M.start_apply (goodAt hp).param c ((BuildingFamily.mem_dom_iff_member (.of_mem (mem_glueDom hp')) (goodAt hp').param).1 hy') k4
      exact (congrArg _ k5).symm.trans ((PtGerm.inv_apply (D.g c) (M.germ _ M.mem_U _ (M.mem_V _ M.mem_U) c)).1 _)) fun p =>
    smoothFamilyAt_theta M (r := fun p : ↥(X.O ∩ (N₀ ∩ N')) => p.1) (p' := fun p => f p.1) continuous_subtype_val.continuousAt (n3' p.2.2.2)
      (Eventually.of_forall fun p => h4.par_eq p.1 (m3 p.2.2.1) (r_nonneg p.2.1)) (Eventually.of_forall fun p c y q h1 => (hF p c y q).2 h1)
  refine ⟨_, Φ, W, hNo.preimage X.isInducing_val.continuous, ⟨m2, n2'⟩, a1, fun x hx => (a3 x hx).1, a2, w1, w2, fun x hx y hy => ?_⟩
  obtain ⟨b1, b2, b3⟩ := a3 x hx
  obtain ⟨c1, c2, c3⟩ := a3 y hy
  generalize Φ x = b at b1 b2 b3
  generalize Φ y = b' at c1 c2 c3
  subst b1
  subst c1
  intro hxy
  have hpO := (trSrc b).down.2
  have hqO := (trSrc b').down.2
  have e1 : M.x (trSrc b').down.1 = M.x (trSrc b).down.1 := hW _ _ hx.2 hy.2 hxy
  have e2 : ∀ c, D.w X'.K ((trSrc b').down.1, M.x (trSrc b').down.1) c = D.w X'.K ((trSrc b).down.1, M.x (trSrc b).down.1) c := fun c => by rw [e1]; exact hxy.w_eq _ c
  have e3 : M.par (trSrc b').down.1 = M.par (trSrc b).down.1 := congrArg D.germ.total (funext fun c => congrArg (ptTau (X.𝓕.T.F c) (D.y c)) (e2 c))
  have e4 : X'.𝓕.parO (trTgt b').down.1 = X'.𝓕.parO (trTgt b).down.1 := by
    rw [b2, c2, h4.par_eq _ (m3 hx.1) (r_nonneg hpO), h4.par_eq _ (m3 hy.1) (r_nonneg hqO), e3]
  refine ⟨?_, fun e he y' => ?_⟩
  · rw [BuildingFamily.gluePar_eq (glueReg (trTgt b).down.2) (goodAt (trTgt b).down.2).param, BuildingFamily.gluePar_eq (glueReg (trTgt b').down.2) (goodAt (trTgt b').down.2).param, e4]
  · obtain ⟨c', y'⟩ := y'
    obtain ⟨c, rfl⟩ := D.e.surjective c'
    -- a representative of `Φ⁻¹[y']`
    obtain ⟨z, hz, hz'⟩ := X.𝓕.T.exists_rep (X.𝓕.parO (trSrc b).down.1) c ((D.g c).inv (D.tau X'.K ((trSrc b).down.1, M.x (trSrc b).down.1) c) (M.tgtPr (trSrc b).down.1 c y'))
    have k1 : trRel b ⟨c, z⟩ ⟨D.e c, y'⟩ := b3 _ _ ((hF ⟨_, hpO, hx⟩ c z y').2 hz'.symm)
    have key : ∀ w w', w' = w → (D.g c).inv (ptTau (X.𝓕.T.F c) (D.y c) w) ((X'.𝓕.S.G (D.e c)).𝒟.proj ((X'.𝓕.T.F (D.e c)).c .exponential ((D.g c).μ (ptTau (X.𝓕.T.F c) (D.y c) w))) y') =
          (X.𝓕.S.G c).𝒟.proj (GluingProfile.exponential.par (ptTau (X.𝓕.T.F c) (D.y c) w).1) z →
        (D.g c).inv (ptTau (X.𝓕.T.F c) (D.y c) w') ((X'.𝓕.S.G (D.e c)).𝒟.proj ((X'.𝓕.T.F (D.e c)).c .exponential ((D.g c).μ (ptTau (X.𝓕.T.F c) (D.y c) w'))) y') =
          (X.𝓕.S.G c).𝒟.proj (GluingProfile.exponential.par (ptTau (X.𝓕.T.F c) (D.y c) w').1) z := by rintro w _ rfl h; exact h
    have k2 : trRel b' ⟨c, z⟩ ⟨D.e c, y'⟩ := c3 _ _ ((hF ⟨_, hqO, hy⟩ c z y').2 (key _ _ (e2 c) hz'.symm))
    rw [symm_apply_eq k1, he _ ((mem_dom_piece hpO).2 hz)]
    exact k2

end ChartData

end SFT
