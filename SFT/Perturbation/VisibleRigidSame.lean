import SFT.Building.Fullness
import SFT.Building.ChartMovedPoints
import SFT.Building.BuildingClosure
import SFT.Building.IndexGlueC1
import SFT.Perturbation.VisibleRigidPoints
import SFT.Perturbation.VisibleRigidTends
import SFT.Perturbation.EndDepth

/-!
# Glued buildings of one chart which agree off hidden parts

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 10 and §18.3 (perturbations which do not see the ends).

* `ChartData.exists_memberIso_along`: an isomorphism of the domains of two glued buildings which agree off a set `S`, as an isomorphism of members of the family of surfaces.
* **`ChartData.eventually_same_of_along`**: let `z_n → w` and `p_n` be parameters in `O`, and let `E_n : Ψ(z_n) → Ψ(p_n)` be isomorphisms of the domains, such that the maps agree off sets `S_n`. If for points `v_n → v`, `v` off the discs and not
  a puncture, there are points `q_n → v` with `E_n[q_n] = [v_n]` and `[q_n] ∉ S_n`, then for large `n` the parameters of the domains are equal, and `E_n` is `[y] ↦ [y]`. No convergence of `p_n` is assumed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

namespace ChartData

variable {X : ChartData δ}

/-- **An isomorphism of the domains of two glued buildings which agree off `S`**, as an isomorphism of the members of the family. -/
theorem exists_memberIso_along {z p : X.Sp 0} (hz : z ∈ X.O) (hp : p ∈ X.O) (e : (glued z hz).dom.Iso (glued p hp).dom) {S : Set (glued z hz).dom.S}
    (h : BuildingData.AgreesAlong e (glued z hz).data (glued p hp).data S) :
    ∃ ψ : (multi (X.𝓕.T.member (X.𝓕.parO z))).Iso (multi (X.𝓕.T.member (X.𝓕.parO p))),
      (∀ c y c' y', e.φ (pr z ⟨c, y⟩) = pr p ⟨c', y'⟩ ↔ ψ.φ (X.𝓕.T.pr (X.𝓕.parO z) c y) = X.𝓕.T.pr (X.𝓕.parO p) c' y') ∧
      (∀ l, l ≠ PointLabel.extra → ψ.φ '' multiMarks (X.𝓕.T.member (X.𝓕.parO z)) l = multiMarks (X.𝓕.T.member (X.𝓕.parO p)) l) ∧
      ((∀ c (y y' : (X.Y c).S), ((⟨c, y'⟩ : (NodedSurface.sigma X.Y).S) ∈ X.K.pts ∨ ∃ i, (⟨c, y'⟩ : (NodedSurface.sigma X.Y).S) ∈ X.A.Υ i) → e.φ (pr z ⟨c, y⟩) = pr p ⟨c, y'⟩ → pr z ⟨c, y⟩ ∉ S) →
        BuildingFamily.AgreesAtPts X.L X.K X.β ψ) := by
  have hO := (goodAt hz).param
  have hO' := (goodAt hp).param
  obtain ⟨m, hm⟩ := BuildingFamily.exists_memberIso (glueReg hz) hO
  obtain ⟨m', hm'⟩ := BuildingFamily.exists_memberIso (glueReg hp) hO'
  let ψ : (multi (X.𝓕.T.member (X.𝓕.parO z))).Iso (multi (X.𝓕.T.member (X.𝓕.parO p))) := (m.symm.trans e).trans m'
  have h1 : ∀ c y, ψ.φ (X.𝓕.T.pr (X.𝓕.parO z) c y) = m'.φ (e.φ (pr z ⟨c, y⟩)) := fun c y =>
    congrArg (fun w => m'.φ (e.φ w)) ((congrArg m.symm.φ (hm c y).symm).trans (m.symm_φ_apply _))
  have h2 : ∀ c y c' y', e.φ (pr z ⟨c, y⟩) = pr p ⟨c', y'⟩ ↔ ψ.φ (X.𝓕.T.pr (X.𝓕.parO z) c y) = X.𝓕.T.pr (X.𝓕.parO p) c' y' := fun c y c' y' =>
    ⟨fun h => (h1 c y).trans ((congrArg m'.φ h).trans (hm' c' y')), fun h => m'.φ.injective ((h1 c y).symm.trans (h.trans (hm' c' y').symm))⟩
  have m1 : ∀ l (S : Set (NodedSurface.sigma X.Y).S), S = multiMarks (markedPieces X.B X.P) l → m.φ '' (pr z '' S) = multiMarks (X.𝓕.T.member (X.𝓕.parO z)) l := by
    rintro l _ rfl
    exact (image_image _ _ _).trans ((image_congr fun w _ => hm w.1 w.2).trans (X.𝓕.T.multiMarks_member (X.𝓕.parO z) l).symm)
  have m1' : ∀ l (S : Set (NodedSurface.sigma X.Y).S), S = multiMarks (markedPieces X.B X.P) l → m'.φ '' (pr p '' S) = multiMarks (X.𝓕.T.member (X.𝓕.parO p)) l := by
    rintro l _ rfl
    exact (image_image _ _ _).trans ((image_congr fun w _ => hm' w.1 w.2).trans (X.𝓕.T.multiMarks_member (X.𝓕.parO p) l).symm)
  have m2 : ∀ l (S : Set (NodedSurface.sigma X.Y).S), S = multiMarks (markedPieces X.B X.P) l → e.φ '' (pr z '' S) = pr p '' S →
      ψ.φ '' multiMarks (X.𝓕.T.member (X.𝓕.parO z)) l = multiMarks (X.𝓕.T.member (X.𝓕.parO p)) l := fun l S hS h => by
    refine (congrArg (ψ.φ '' ·) (m1 l S hS).symm).trans (Eq.trans ?_ ((congrArg (m'.φ '' ·) h).trans (m1' l S hS)))
    refine (image_image _ _ _).trans (Eq.trans ?_ (image_image _ _ _).symm)
    exact image_congr fun w _ => congrArg (fun w => m'.φ (e.φ w)) (m.symm_φ_apply w)
  have m3 : ∀ {A : Set (glued z hz).dom.S} {A' : Set (glued p hp).dom.S}, (∀ x, e.φ x ∈ A' ↔ x ∈ A) → e.φ '' A = A' := fun {A A'} h => by
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (h x).2 hx
    · intro hw
      obtain ⟨x, rfl⟩ := e.φ.surjective w
      exact ⟨x, (h x).1 hw, rfl⟩
  refine ⟨ψ, h2, fun l hl => ?_, fun hS => ?_⟩
  · cases l with
    | neg => exact m2 .neg X.B.neg rfl (m3 h.neg)
    | mark => exact m2 .mark X.B.mark rfl (m3 h.mark)
    | pos => exact m2 .pos X.B.pos rfl (m3 h.pos)
    | extra => exact absurd rfl hl
  · obtain ⟨s, hs⟩ := h.comm_a
    refine ⟨s, fun c y y' hy hy' he => ?_⟩
    have he' := (h2 c y c y').2 he
    have hoff : y' ∉ (X.𝓕.S.G c).𝒟.union := hy'.elim (fun h => X.𝓕.con_notMem_union X.K X.hB ⟨_, h⟩) fun ⟨i, h⟩ => X.anchor_off i _ h
    have hnp : (⟨c, y'⟩ : (NodedSurface.sigma X.Y).S) ∉ X.B.punct := hy'.elim (fun h => X.K.notMem_punct h (X.K.self_mem h)) fun ⟨i, h⟩ => X.A.off i _ h
    have d : (⟨c, y⟩ : (NodedSurface.sigma X.Y).S) ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar z.1) := (BuildingFamily.mem_dom_iff_member (glueReg hz) hO).2 hy
    have d' : (⟨c, y'⟩ : (NodedSurface.sigma X.Y).S) ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1) := MultiDisks.core_subset_dom (mem_dom_of_core hoff p)
    have k2 : pr p ⟨c, y'⟩ ∉ (glued p hp).data.punct := fun h' => hnp ((pr_mem_punct hp d').1 h')
    have k1 : pr z ⟨c, y⟩ ∉ (glued z hz).data.punct := fun h' => k2 (he' ▸ (h.punct _).2 h')
    have k0 := hS c y y' hy' he'
    have k3 : glueMap X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO z) z.1 (pr z ⟨c, y⟩) = repVal X.𝓕.𝔅 X.L X.β z.1 ⟨c, y⟩ := glueMap_proj X.𝓕.𝔅 X.L (X.𝓕.agrees_parO z) X.hβ z.1 d
    have k3' : glueMap X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO p) p.1 (pr p ⟨c, y'⟩) = repVal X.𝓕.𝔅 X.L X.β p.1 ⟨c, y'⟩ := glueMap_proj X.𝓕.𝔅 X.L (X.𝓕.agrees_parO p) X.hβ p.1 d'
    have k4 := h.comm_u _ k1 k0
    have k5 := hs _ k1 k0
    have k7 := h.floor (pr z ⟨c, y⟩)
    rw [he'] at k4 k5 k7
    have k6 := emb_glueQ (X.𝓕.agrees_parO z) (mem_range hz _ k1)
    have k6' := emb_glueQ (X.𝓕.agrees_parO p) (mem_range hp _ k2)
    have k8 : (glued z hz).data.floor (pr z ⟨c, y⟩) = floorIndex p.1.1 (X.B.floor ⟨c, y'⟩) := k7.symm.trans (glueBuilding_floor (X.𝓕.agrees_parO p) (mem_glueDom hp) d')
    refine Prod.ext ?_ ?_
    · refine (congrArg Prod.fst k3').symm.trans (k5.trans ?_)
      exact congrArg₂ (fun (a : ℝ) i => a + s i) (congrArg Prod.fst k3) k8
    · refine (congrArg Prod.snd k3').symm.trans (k6'.symm.trans ?_)
      have k9 := congrArg Prod.snd k3
      exact (congrArg X.L.emb k4).trans (k6.trans k9)

/-- The constraint points and the anchors do not lie in the discs, and they are not punctures. -/
theorem special_off {c : X.I} {v : (X.Y c).S} (h : (⟨c, v⟩ : (NodedSurface.sigma X.Y).S) ∈ X.K.pts ∨ ∃ i, (⟨c, v⟩ : (NodedSurface.sigma X.Y).S) ∈ X.A.Υ i) :
    v ∉ (X.𝓕.S.G c).𝒟.union ∧ (⟨c, v⟩ : (NodedSurface.sigma X.Y).S) ∉ X.B.punct :=
  h.elim (fun h => ⟨X.𝓕.con_notMem_union X.K X.hB ⟨_, h⟩, X.K.notMem_punct h (X.K.self_mem h)⟩) fun ⟨i, h⟩ => ⟨X.anchor_off i _ h, X.A.off i _ h⟩

/-- **Glued buildings which agree off sets `S_n` which are not seen near the points off the punctures**: for large `n` the parameters of the domains are equal, and the isomorphism is `[y] ↦ [y]`. -/
theorem eventually_same_of_along [CompactSpace Q] {ι : Type} {𝒰 : Ultrafilter ι} {z p : ι → X.Sp 0} (hz : ∀ n, z n ∈ X.O) (hp : ∀ n, p n ∈ X.O) {w : X.Sp 0} (hw : w ∈ X.O) (hl : Tendsto z 𝒰 (𝓝 w))
    (e : ∀ n, (glued (z n) (hz n)).dom.Iso (glued (p n) (hp n)).dom) {S : ∀ n, Set (glued (z n) (hz n)).dom.S} (h : ∀ᶠ n in 𝒰, BuildingData.AgreesAlong (e n) (glued (z n) (hz n)).data (glued (p n) (hp n)).data (S n))
    (hb : ∀ c (v : (X.Y c).S), v ∉ (X.𝓕.S.G c).𝒟.union → (⟨c, v⟩ : (NodedSurface.sigma X.Y).S) ∉ X.B.punct → ∀ v' : ι → (X.Y c).S, Tendsto v' 𝒰 (𝓝 v) →
      ∃ q : ι → (X.Y c).S, Tendsto q 𝒰 (𝓝 v) ∧ ∀ᶠ n in 𝒰, (e n).φ (pr (z n) ⟨c, q n⟩) = pr (p n) ⟨c, v' n⟩ ∧ pr (z n) ⟨c, q n⟩ ∉ S n) :
    ∀ᶠ n in 𝒰, X.𝓕.parO (p n) = X.𝓕.parO (z n) ∧ ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar (z n).1), (e n).φ (pr (z n) y) = pr (p n) y := by
  classical
  -- the isomorphisms of the members, for all `n`
  obtain ⟨n₀, hn₀⟩ := h.exists
  have hψ : ∀ n, ∃ ψ : (multi (X.𝓕.T.member (X.𝓕.parO (z n)))).Iso (multi (X.𝓕.T.member (X.𝓕.parO (p n)))),
      ∀ c y c' y', (e n).φ (pr (z n) ⟨c, y⟩) = pr (p n) ⟨c', y'⟩ ↔ ψ.φ (X.𝓕.T.pr (X.𝓕.parO (z n)) c y) = X.𝓕.T.pr (X.𝓕.parO (p n)) c' y' := fun n => by
    obtain ⟨m, hm⟩ := BuildingFamily.exists_memberIso (glueReg (hz n)) (goodAt (hz n)).param
    obtain ⟨m', hm'⟩ := BuildingFamily.exists_memberIso (glueReg (hp n)) (goodAt (hp n)).param
    have h1 : ∀ c y, ((m.symm.trans (e n)).trans m').φ (X.𝓕.T.pr (X.𝓕.parO (z n)) c y) = m'.φ ((e n).φ (pr (z n) ⟨c, y⟩)) := fun c y =>
      congrArg (fun w => m'.φ ((e n).φ w)) ((congrArg m.symm.φ (hm c y).symm).trans (m.symm_φ_apply _))
    exact ⟨(m.symm.trans (e n)).trans m', fun c y c' y' => ⟨fun h => (h1 c y).trans ((congrArg m'.φ h).trans (hm' c' y')), fun h => m'.φ.injective ((h1 c y).symm.trans (h.trans (hm' c' y').symm))⟩⟩
  have hψ' : ∀ n, ∃ ψ : (multi (X.𝓕.T.member (X.𝓕.parO (z n)))).Iso (multi (X.𝓕.T.member (X.𝓕.parO (p n)))),
      (∀ c y c' y', (e n).φ (pr (z n) ⟨c, y⟩) = pr (p n) ⟨c', y'⟩ ↔ ψ.φ (X.𝓕.T.pr (X.𝓕.parO (z n)) c y) = X.𝓕.T.pr (X.𝓕.parO (p n)) c' y') ∧
      (BuildingData.AgreesAlong (e n) (glued (z n) (hz n)).data (glued (p n) (hp n)).data (S n) →
        (∀ l, l ≠ PointLabel.extra → ψ.φ '' multiMarks (X.𝓕.T.member (X.𝓕.parO (z n))) l = multiMarks (X.𝓕.T.member (X.𝓕.parO (p n))) l) ∧
        ((∀ c (y y' : (X.Y c).S), ((⟨c, y'⟩ : (NodedSurface.sigma X.Y).S) ∈ X.K.pts ∨ ∃ i, (⟨c, y'⟩ : (NodedSurface.sigma X.Y).S) ∈ X.A.Υ i) → (e n).φ (pr (z n) ⟨c, y⟩) = pr (p n) ⟨c, y'⟩ → pr (z n) ⟨c, y⟩ ∉ S n) →
          BuildingFamily.AgreesAtPts X.L X.K X.β ψ)) := fun n => by
    by_cases hn : BuildingData.AgreesAlong (e n) (glued (z n) (hz n)).data (glued (p n) (hp n)).data (S n)
    · obtain ⟨ψ, a1, a2, a3⟩ := exists_memberIso_along (hz n) (hp n) (e n) hn
      exact ⟨ψ, a1, fun _ => ⟨a2, a3⟩⟩
    · obtain ⟨ψ, a1⟩ := hψ n
      exact ⟨ψ, a1, fun h => absurd h hn⟩
  choose ψ hψ1 hψ2 using hψ'
  have hT : FamilySystem.TendsId 𝒰 ψ := FamilySystem.tendsId_of_bwd ψ X.hB.finite_punct fun c v hv hvp v' hv' => by
    obtain ⟨q, h1, h2⟩ := hb c v hv hvp v' hv'
    exact ⟨q, h1, h2.mono fun n hn => (hψ1 n c _ c _).1 hn.1⟩
  -- the special points are seen
  have hsp : ∀ᶠ n in 𝒰, ∀ v : {v : (NodedSurface.sigma X.Y).S // v ∈ X.K.pts ∨ ∃ i, v ∈ X.A.Υ i}, ∀ y : (X.Y v.1.1).S, (e n).φ (pr (z n) ⟨v.1.1, y⟩) = pr (p n) v.1 → pr (z n) ⟨v.1.1, y⟩ ∉ S n := by
    have hfin : {v : (NodedSurface.sigma X.Y).S | v ∈ X.K.pts ∨ ∃ i, v ∈ X.A.Υ i}.Finite := by
      refine (X.K.pts.finite_toSet).union ?_
      have h1 : {v : (NodedSurface.sigma X.Y).S | ∃ i, v ∈ X.A.Υ i} = ⋃ i, (X.A.Υ i : Set (NodedSurface.sigma X.Y).S) := by ext v; simp
      have h2 : {v : (NodedSurface.sigma X.Y).S | ∃ i, v ∈ X.A.Υ i}.Finite := by rw [h1]; exact finite_iUnion fun i => (X.A.Υ i).finite_toSet
      exact h2
    have : Finite {v : (NodedSurface.sigma X.Y).S // v ∈ X.K.pts ∨ ∃ i, v ∈ X.A.Υ i} := hfin.to_subtype
    refine eventually_all.2 fun ⟨⟨c, v⟩, hv⟩ => ?_
    obtain ⟨q, -, h2⟩ := hb c v (special_off hv).1 (special_off hv).2 (fun _ => v) tendsto_const_nhds
    refine h2.mono fun n hn y hy => ?_
    have h3 : pr (z n) ⟨c, y⟩ = pr (z n) ⟨c, q n⟩ := (e n).φ.injective (hy.trans hn.1.symm)
    rw [h3]; exact hn.2
  -- the parameters are the same
  have hA := X.anchor_off
  have hα := admissible_markedPieces X.hB (pts_finite (X := X)) pts_disjoint
  have : ∀ c, Fintype (markedPieces X.B X.P c).marks := fun c => (hα c).finite.fintype
  have hgood : ∀ᶠ p in 𝓝 w, X.𝓕.GoodAt X.K X.β X.g p := mem_of_superset (X.isOpen_U.mem_nhds (O_subset hw)) fun p h => X.good p h
  have ho : Tendsto (fun n => X.𝓕.parO (z n)) 𝒰 (𝓝 (X.𝓕.parO w)) := tendsto_parO hz hw rfl (mem_glueDom hw) (.of_tendsto ((continuous_fst.tendsto w).comp hl)) ((continuous_snd.tendsto w).comp hl)
  have hfin := BuildingFamily.eventually_parO_eq_pts X.hβ hA hα (isStable_markedPieces X.hB pts_finite pts_disjoint X.stable) X.pts_eq hgood hl ho (fun n => mem_glueDom (hz n)) (fun n => mem_glueDom (hp n))
    (fun n => (goodAt (hp n)).param) (fun n => sat (hz n)) (fun n => sat (hp n)) ψ (h.mono fun n hn => (hψ2 n hn).1)
    (by
      filter_upwards [h, hsp] with n a1 a2
      exact (hψ2 n a1).2 fun c y y' hy' he => a2 ⟨⟨c, y'⟩, hy'⟩ y he) hT
  filter_upwards [hfin] with n hn
  exact ⟨hn.1, fun ⟨c, y⟩ hy => (hψ1 n c y c y).2 (hn.2 c y ((BuildingFamily.mem_dom_iff_member (glueReg (hz n)) (goodAt (hz n)).param).1 hy))⟩

end ChartData

end SFT
