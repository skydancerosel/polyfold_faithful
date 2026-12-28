import SFT.Invariance.PartDiscs
import SFT.Perturbation.UniqueSurfacesMaps

/-!
# The local form of a field of discs, for a building and its parts

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18.3.

Let `C` be a part of `B`, `B` with one floor, with compatible charts at `B` and `C`.

* `PreChart.Part.parRes`, `famPar_eq`: the parameters `(ã, v)` of the member at the part are a linear function of those of the member at `B`.
* `PreChart.Part.PieceIso.uOf_eq`: on compact parts of the core the maps `ũ` agree up to the shift which gives the levels at the anchors of the chart at the part.
* **`PreChart.Part.hasDiscForm`**: if the discs of the members at the free puncture `e(z)` are those of the parts, and if the discs at the part have the local form at `z`, then the discs of the members have the local form at `e(z)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface Building ChartData SFT.Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

namespace PreChart.Part

variable [T2Space Q] [HasProperEmbedding E Q] {δ : WeightSequence J} {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {C : BuildingData H (NodedSurface.sigma Y')} {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ} {L : BaseLoops B N} {R : TargetProj L}
  {D : PreChart δ B hB L R} {hC : C.IsBuilding 3 (δ.δ 0).δ} {e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S} (𝔮 : D.Part hC e)
  {β : ℝ → ℝ} {hβ : IsCutoff β} {S : D.Dom hβ} {S' : 𝔮.D'.Dom hβ}

/-! ## 1. The parameters -/

include 𝔮 in
theorem node_map (c' : I') (k : (Y' c').nodes) : Sym2.map (𝔮.emb.f c').f k.1 ∈ (Y (𝔮.emb.κ c')).nodes := by
  obtain ⟨k, hk⟩ := k
  induction k using Sym2.ind with
  | _ x y =>
    have h1 : s((⟨c', x⟩ : (NodedSurface.sigma Y').S), ⟨c', y⟩) ∈ (NodedSurface.sigma Y').nodes := mk_mem_nodes_sigma.2 hk
    have h2 := (𝔮.agree.nodes _ _).2 h1
    rw [𝔮.emb.spec, 𝔮.emb.spec] at h2
    exact mk_mem_nodes_sigma.1 h2

variable (S S') in
/-- **The parameters `(ã, v)` of the member at the part**, as a function of those of the member at `B`. -/
def parRes (b : ParOf (D.chart S)) : ParOf (𝔮.D'.chart S') := fun c' => (fun k => (b (𝔮.emb.κ c')).1 ⟨_, 𝔮.node_map c' k⟩, 𝔮.lam (fun c => (b c).2) c')

theorem contDiff_parRes : ContDiff ℝ ∞ (𝔮.parRes S S') := by
  refine contDiff_pi.2 fun c' => ContDiff.prodMk (contDiff_pi.2 fun k => ?_) ?_
  · exact (contDiff_apply ℝ ℂ _).comp (contDiff_fst.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun c => ((D.chart S).𝓕.S.G c).Param) (𝔮.emb.κ c')).contDiff)
  · have h2 : ContDiff ℝ ∞ (fun b : ∀ c, (D.𝓕.S.G c).Param => ((fun c => (b c).2) : D.𝓕.DefPar)) := contDiff_pi.2 fun c => contDiff_snd.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun c => (D.𝓕.S.G c).Param) c).contDiff
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun c => (𝔮.D'.𝓕.S.G c).𝔡.E) c').contDiff.comp ((𝔮.lam.restrictScalars ℝ).contDiff.comp h2)

namespace PieceIso

variable {𝔮} {p : (D.chart S).Sp 0} {q : (𝔮.D'.chart S').Sp 0} (P : 𝔮.PieceIso S S' p q)

include P in
theorem famPar_eq : (𝔮.D'.chart S').𝓕.famPar q = 𝔮.parRes S S' ((D.chart S).𝓕.famPar p) := by
  funext c'
  refine Prod.ext (funext fun k => ?_) ?_
  · obtain ⟨k, hk⟩ := k
    induction k using Sym2.ind with
    | _ x y =>
      have h1 : s((⟨c', x⟩ : (NodedSurface.sigma Y').S), ⟨c', y⟩) ∈ (NodedSurface.sigma Y').nodes := mk_mem_nodes_sigma.2 hk
      change glPar q.1 s((⟨c', x⟩ : (NodedSurface.sigma Y').S), ⟨c', y⟩) = glPar p.1 (Sym2.map (Sigma.mk (𝔮.emb.κ c')) (Sym2.map (𝔮.emb.f c').f s(x, y)))
      refine ((glPar_floor 𝔮.top (x := (𝔮.res p).1) (by rw [P.eq]; rfl) _).trans (𝔮.agree.glPar_resG 𝔮.htop 𝔮.hR p.1 h1)).trans ?_
      exact congrArg (glPar p.1) (congrArg₂ (fun a b => s(a, b)) (𝔮.emb.spec c' x) (𝔮.emb.spec c' y))
  · rw [P.eq]; rfl

/-! ## 2. The maps -/

theorem exists_mval : (ChartData.glued p P.hp).data.IsFlat → ∃ c : ℝ, ∀ y ∈ MultiDisks.dom 𝔮.D'.𝓕.𝔅.𝒟 (gluePar q.1), y ∉ C.punct →
    mval (X := D.chart S) p P.hp (e y) = ((mval (X := 𝔮.D'.chart S') q P.hq y).1 + c, (mval (X := 𝔮.D'.chart S') q P.hq y).2) := fun hf => by
  obtain ⟨c, hc⟩ := a_incOf P.hW P.Φ hf
  refine ⟨c, fun y hy hyp => ?_⟩
  have h1 : ChartData.pr (X := 𝔮.D'.chart S') q y ∉ (ChartData.glued q P.hq).data.punct := fun h => hyp ((glueBuilding_mem_punct (ChartData.mem_glueDom P.hq) hy).1 h)
  have h2 := P.inc_pr hy
  refine Prod.ext ?_ ?_
  · exact (congrArg (ChartData.glued p P.hp).data.a h2).symm.trans (hc _ h1)
  · exact (congrArg (ChartData.glued p P.hp).data.u h2).symm.trans (u_incOf P.hW P.Φ hf h1)

end PieceIso

variable (S') in
/-- The shift which gives the levels at the anchors of the chart at the part. -/
def shiftOf (u : CoreMap (D.chart S)) : ℝ := (𝔮.D'.chart S').lam 0 - (((𝔮.D'.chart S').A.Υ 0).card : ℝ)⁻¹ * ∑ υ ∈ (𝔮.D'.chart S').A.Υ 0, (u (e υ)).1

/-- **The maps `ũ` agree up to the shift** at the points of a set which contains the anchors. -/
theorem PieceIso.uOf_eq {p : (D.chart S).Sp 0} {q : (𝔮.D'.chart S').Sp 0} (P : 𝔮.PieceIso S S' p q) (h0 : B.top = 0) (hf : (ChartData.glued p P.hp).data.IsFlat) {K : Set (NodedSurface.sigma Y').S} (hA : ∀ υ ∈ (𝔮.D'.chart S').A.Υ 0, υ ∈ K) (hK : ∀ y ∈ K, y ∉ C.punct)
    (hv : ∀ y ∈ e '' K, y ∈ MultiDisks.dom D.𝓕.𝔅.𝒟 (gluePar p.1) ∧ repVal (D.chart S).𝓕.𝔅 (D.chart S).L (D.chart S).β p.1 y = tShift (gluedShift p.1.1 (flo (D.chart S).hB y)) (uOf (X := D.chart S) p y))
    (hv' : ∀ y ∈ K, y ∈ MultiDisks.dom 𝔮.D'.𝓕.𝔅.𝒟 (gluePar q.1) ∧ repVal (𝔮.D'.chart S').𝓕.𝔅 (𝔮.D'.chart S').L (𝔮.D'.chart S').β q.1 y = tShift (gluedShift q.1.1 (flo (𝔮.D'.chart S').hB y)) (uOf (X := 𝔮.D'.chart S') q y)) :
    ∀ y ∈ K, uOf (X := 𝔮.D'.chart S') q y = tShift (𝔮.shiftOf S' (uOf (X := D.chart S) p)) (uOf (X := D.chart S) p (e y)) := by
  let X := D.chart S
  let X' := 𝔮.D'.chart S'
  have hsh : ∀ (r : Fin X.B.top → ℝ) (i : Fin (X.B.top + 1)), gluedShift r i = 0 := fun r i => gluedShift_of_zero (fun j => absurd (h0 ▸ j.2 : j.1 < 0) (Nat.not_lt_zero _)) i
  have hsh' : ∀ (r : Fin X'.B.top → ℝ) (i : Fin (X'.B.top + 1)), gluedShift r i = 0 := fun r i => gluedShift_of_zero (fun j => absurd (𝔮.top ▸ j.2 : j.1 < 0) (Nat.not_lt_zero _)) i
  obtain ⟨c, hc⟩ := P.exists_mval hf
  have h1 : ∀ y ∈ K, uOf (X := X') q y = ((uOf (X := X) p (e y)).1 + -c, (uOf (X := X) p (e y)).2) := fun y hy => by
    obtain ⟨a1, a2⟩ := hv _ (mem_image_of_mem e hy)
    obtain ⟨b1, b2⟩ := hv' y hy
    have a3 := (repVal_eq_mval (X := X) P.hp a1 fun h => hK y hy ((𝔮.hR.punct y).1 h)).symm.trans a2
    have b3 := (repVal_eq_mval (X := X') P.hq b1 (hK y hy)).symm.trans b2
    rw [hsh, hc y b1 (hK y hy)] at a3
    rw [hsh'] at b3
    have a4 : ((mval (X := X') q P.hq y).1 + c, L.emb (mval (X := X') q P.hq y).2) = ((uOf (X := X) p (e y)).1 + 0, (uOf (X := X) p (e y)).2) := a3
    have b4 : ((mval (X := X') q P.hq y).1, L.emb (mval (X := X') q P.hq y).2) = ((uOf (X := X') q y).1 + 0, (uOf (X := X') q y).2) := b3
    obtain ⟨a5, a6⟩ := Prod.mk.inj a4
    obtain ⟨b5, b6⟩ := Prod.mk.inj b4
    exact Prod.ext (by change (uOf (X := X') q y).1 = (uOf (X := X) p (e y)).1 + -c; linarith) (b6.symm.trans a6)
  have h2 : X'.level q 0 = X'.lam 0 := congrFun (level_eq P.hq) 0
  have h3 : 𝔮.shiftOf S' (uOf (X := X) p) = -c := by
    have h4 : ∑ x ∈ X'.A.Υ 0, (uOf (X := X') q x).1 = ∑ x ∈ X'.A.Υ 0, (uOf (X := X) p (e x)).1 + (X'.A.Υ 0).card * -c := by
      refine (Finset.sum_congr rfl fun x hx => congrArg Prod.fst (h1 x (hA x hx))).trans (Finset.sum_add_distrib.trans ?_)
      exact congrArg (_ + ·) ((Finset.sum_const _).trans (nsmul_eq_mul _ _))
    have h5 : ((X'.A.Υ 0).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 (X'.A.nonempty 0))
    have h6 : ((X'.A.Υ 0).card : ℝ)⁻¹ * ∑ x ∈ X'.A.Υ 0, (uOf (X := X') q x).1 = X'.lam 0 := h2
    rw [h4, mul_add, inv_mul_cancel_left₀ h5] at h6
    change X'.lam 0 - ((X'.A.Υ 0).card : ℝ)⁻¹ * ∑ υ ∈ X'.A.Υ 0, (uOf (X := X) p (e υ)).1 = -c
    linarith
  intro y hy
  rw [h3]; exact h1 y hy

/-! ## 3. The local form -/

variable (S S') in
/-- A function of the parameters and of the maps at the part, as a function of those at `B`. -/
def pullFun {V : Type} (l : ParOf (𝔮.D'.chart S') → CoreMap (𝔮.D'.chart S') → V) (b : ParOf (D.chart S)) (u : CoreMap (D.chart S)) : V := l (𝔮.parRes S S' b) fun y => tShift (𝔮.shiftOf S' u) (u (e y))

theorem levelSmoothOn_pullFun {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set (NodedSurface.sigma Y').S} {𝒰 : Set (ParOf (𝔮.D'.chart S') × CoreMap (𝔮.D'.chart S'))} {l : ParOf (𝔮.D'.chart S') → CoreMap (𝔮.D'.chart S') → V}
    (h : LevelSmoothOn K 𝒰 l) (hA : ∀ υ ∈ (𝔮.D'.chart S').A.Υ 0, υ ∈ K) :
    LevelSmoothOn (e '' K) {y | (𝔮.parRes S S' y.1, fun x => tShift (𝔮.shiftOf S' y.2) (y.2 (e x))) ∈ 𝒰} (𝔮.pullFun S S' l) := by
  have h1 := h.comp_map (K' := e '' K) (B' := ParOf (D.chart S) × ℝ) (M' := ℝ × RN N) (O := univ) isOpen_univ (c := fun b => 𝔮.parRes S S' b.1) (𝔮.contDiff_parRes.comp contDiff_fst).contDiffOn (θ := fun _ => e)
    (fun b _ x _ => ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (b, x) (𝔮.agree.emb.smooth x) contMDiffAt_snd) (fun _ _ x hx => mem_image_of_mem e hx) (q := fun y => ((y.2.2.1 + y.1.2, y.2.2.2) : ℝ × RN N)) (fun b _ x _ w => ?_)
  · have h2 : LevelSmoothOn (B := ParOf (D.chart S)) (e '' K) univ fun _ u => 𝔮.shiftOf (S := S) S' u := by
      refine LevelSmoothOn.congr (LevelSmoothOn.sub (levelSmoothOn_const _) (LevelSmoothOn.mul (levelSmoothOn_const _) (LevelSmoothOn.sum _ isDom_univ fun υ hυ => ?_))) fun _ _ _ => rfl
      have h3 : LevelSmoothOn (B := ParOf (D.chart S)) (M := ℝ × RN N) (e '' K) {q | q.1 ∈ univ} fun _ u => u (e υ) := levelSmoothOn_eval isOpen_univ (x := fun _ => e υ) (fun _ _ => contMDiffAt_const) fun _ _ => mem_image_of_mem e (hA υ hυ)
      exact (h3.mono isDom_univ fun _ _ => mem_univ _).clm_comp (ContinuousLinearMap.fst ℝ ℝ (RN N))
    have h4 := h1.subst h2
    have h5 : {y : ParOf (D.chart S) × CoreMap (D.chart S) | (𝔮.parRes S S' y.1, fun x => tShift (𝔮.shiftOf S' y.2) (y.2 (e x))) ∈ 𝒰} = {y | y ∈ univ ∧ ((y.1, 𝔮.shiftOf S' y.2), y.2) ∈ {y : (ParOf (D.chart S) × ℝ) × CoreMap (D.chart S) | y.1 ∈ univ ∧ (𝔮.parRes S S' y.1.1, fun x => ((y.2 (e x)).1 + y.1.2, (y.2 (e x)).2)) ∈ 𝒰}} :=
      Set.ext fun y => ⟨fun h => ⟨mem_univ _, mem_univ _, h⟩, fun h => h.2.2⟩
    exact Eq.subst (motive := fun s => LevelSmoothOn (e '' K) s (𝔮.pullFun S S' l)) h5.symm h4
  · have a1 : ContMDiffAt (𝓘(ℝ, ParOf (D.chart S) × ℝ).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, ℝ × RN N))) 𝓘(ℝ, ℝ × RN N) ∞ (fun y : (ParOf (D.chart S) × ℝ) × ((NodedSurface.sigma Y').S × (ℝ × RN N)) => y.2.2) (b, (x, w)) := contMDiffAt_snd.comp _ contMDiffAt_snd
    have a2 : ContMDiffAt (𝓘(ℝ, ParOf (D.chart S) × ℝ).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, ℝ × RN N))) 𝓘(ℝ, ParOf (D.chart S) × ℝ) ∞ (fun y : (ParOf (D.chart S) × ℝ) × ((NodedSurface.sigma Y').S × (ℝ × RN N)) => y.1) (b, (x, w)) := contMDiffAt_fst
    have a3 := (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := RN N) (n := ∞)).contMDiff.contMDiffAt.comp _ a1
    have a4 := (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := RN N) (n := ∞)).contMDiff.contMDiffAt.comp _ a1
    have a5 := (contDiff_snd (𝕜 := ℝ) (E := ParOf (D.chart S)) (F := ℝ) (n := ∞)).contMDiff.contMDiffAt.comp _ a2
    exact (a3.add a5).prodMk_space a4

/-- **The coordinate at the part gives the coordinate at the building**, in the discs of the families. -/
theorem PieceIso.reads {p : (D.chart S).Sp 0} {q : (𝔮.D'.chart S').Sp 0} (P : 𝔮.PieceIso S S' p q) {d d' : DiscFam δ} {z : (NodedSurface.sigma Y').S} (hz : z ∈ C.neg ∪ C.pos) (hz' : e z ∈ B.neg ∪ B.pos)
    (h : DiscAlong (X := (ChartData.glued q P.hq).dom) (Y := (ChartData.glued p P.hp).dom) P.inc (ChartData.pr (X := 𝔮.D'.chart S') q z) (d' (ChartData.glued q P.hq) _) (d (ChartData.glued p P.hp) _)) {k : ℂ → ℂ}
    (hr : Reads (𝔮.D'.chart S') q hz (d' (ChartData.glued q P.hq)) k) : Reads (D.chart S) p hz' (d (ChartData.glued p P.hp)) k := by
  have hk := hr.isCoord
  obtain ⟨h', a1, a2⟩ := hr
  obtain ⟨h₁, h₂, b1, b2, b3⟩ := h
  have hzc : z ∈ MultiDisks.core 𝔮.D'.𝓕.𝔅.𝒟 (gluePar q.1) := free_mem_core (X := 𝔮.D'.chart S') hz q
  have hzd := MultiDisks.core_subset_dom hzc
  obtain ⟨h₃, b4, b5⟩ : ∃ h₃ : CoordAt (ChartData.glued p P.hp).dom (ChartData.pr (X := D.chart S) p (e z)), d (ChartData.glued p P.hp) (ChartData.pr (X := D.chart S) p (e z)) = Perturbation.DiscAt.mk h₃ ∧ h₃.1 = h₂.1 := by
    rw [← P.inc_pr hzd]; exact ⟨h₂, b2, rfl⟩
  obtain ⟨c, hc, b6⟩ := Perturbation.DiscAt.mk_eq.1 (a1.symm.trans b1)
  have t1 : Tendsto (ChartData.pr (X := 𝔮.D'.chart S') q) (𝓝 z) (𝓝 (ChartData.pr (X := 𝔮.D'.chart S') q z)) := MultiDisks.continuousAt_proj _ hzd
  have h3 : Reads (D.chart S) p hz' (d (ChartData.glued p P.hp)) fun w => c⁻¹ * k w := by
    refine ⟨h₃, b4, ?_⟩
    refine (𝔮.agree.emb.emb.map_nhds_eq z).ge ?_
    change ∀ᶠ y in 𝓝 z, h₃.1 (ChartData.pr (X := D.chart S) p (e y)) = c⁻¹ * k ((D.chart S).𝓕.𝔅.free (e z) hz' (e y))
    filter_upwards [t1.eventually b3, t1.eventually b6, a2, 𝔮.eventually_free hz hz', MultiDisks.isOpen_core.mem_nhds hzc] with y c1 c2 c3 c4 c5
    rw [b5]
    have c6 : h₂.1 (ChartData.pr (X := D.chart S) p (e y)) = h₁.1 (ChartData.pr (X := 𝔮.D'.chart S') q y) := by rw [← P.inc_pr (MultiDisks.core_subset_dom c5)]; exact c1
    refine c6.trans ?_
    have c7 : h'.1 (ChartData.pr (X := 𝔮.D'.chart S') q y) = c * h₁.1 (ChartData.pr (X := 𝔮.D'.chart S') q y) := c2
    have c8 : (D.chart S).𝓕.𝔅.free (e z) hz' (e y) = (𝔮.D'.chart S').𝓕.𝔅.free z hz y := c4
    rw [c8, ← c3, c7, inv_mul_cancel_left₀ hc]
  exact h3.congr hk ⟨c⁻¹, inv_ne_zero hc, Eventually.of_forall fun _ => rfl⟩

variable (S S') in
/-- **The local form of the discs passes from a part to the building.** Let `d'` have the local form at the free puncture `z` in the chart at the part, and let for `p` near the centre the discs `d` of the member at `[e(z)]` be those of `d'` at the part. Then `d` has the local form at `e(z)`. -/
theorem hasDiscForm (h0 : B.top = 0) (ht : Tendsto (fun p => (𝔮.D'.chart S').retr (𝔮.res p)) (𝓝 (D.chart S).center) (𝓝 (𝔮.D'.chart S').center)) {d d' : DiscFam δ} {z : (NodedSurface.sigma Y').S} (hz : z ∈ C.neg ∪ C.pos) (hz' : e z ∈ B.neg ∪ B.pos)
    (h : HasDiscForm (𝔮.D'.chart S') (𝔮.D'.chart S').center hz d')
    (hP : ∀ᶠ p in 𝓝 (D.chart S).center, p ∈ (D.chart S).O → ∃ P : 𝔮.PieceIso S S' p ((𝔮.D'.chart S').retr (𝔮.res p)), (ChartData.glued p P.hp).data.IsFlat ∧
      DiscAlong (X := (ChartData.glued _ P.hq).dom) (Y := (ChartData.glued p P.hp).dom) P.inc (ChartData.pr (X := 𝔮.D'.chart S') _ z) (d' (ChartData.glued _ P.hq) _) (d (ChartData.glued p P.hp) _)) :
    HasDiscForm (D.chart S) (D.chart S).center hz' d := by
  obtain ⟨m, K₀, 𝒰₀, l, G, hK₀, -, hl₀, hm, hG, hr⟩ := h
  let X := D.chart S
  let X' := 𝔮.D'.chart S'
  let K : Set (NodedSurface.sigma Y').S := K₀ ∪ {υ | υ ∈ X'.A.Υ 0}
  have hK : Core X' K := ⟨hK₀.1.union (Finset.finite_toSet _).isCompact, fun x hx => hx.elim (hK₀.2 x) fun h1 h2 => (X'.anchor_spec 0 x h1).2 (h2.elim (fun h3 => BuildingData.punct_subset_special h3) fun h3 => Or.inr h3)⟩
  have hl := hl₀.superset (K' := K) subset_union_left
  have hA : ∀ υ ∈ X'.A.Υ 0, υ ∈ K := fun υ hυ => Or.inr hυ
  have hKe : Core X (e '' K) := ⟨hK.1.image 𝔮.agree.emb.emb.continuous, by
    rintro _ ⟨y, hy, rfl⟩ h1
    exact hK.2 y hy (𝔮.hR.of_mem_ends hB h1)⟩
  have hvis := visible_center (X := X) hKe
  have hvis' := ht.eventually (visible_center (X := X') hK)
  have hR := ht.eventually hr
  have key : ∀ᶠ p in 𝓝 X.center, ∀ hp : p ∈ X.O, ∃ P : 𝔮.PieceIso S S' p (X'.retr (𝔮.res p)), DiscAlong (X := (ChartData.glued _ P.hq).dom) (Y := (ChartData.glued p P.hp).dom) P.inc (ChartData.pr (X := 𝔮.D'.chart S') _ z) (d' (ChartData.glued _ P.hq) _) (d (ChartData.glued p P.hp) _) ∧
      X'.𝓕.famPar (X'.retr (𝔮.res p)) = 𝔮.parRes S S' (X.𝓕.famPar p) ∧ ∀ y ∈ K, uOf (X := X') (X'.retr (𝔮.res p)) y = tShift (𝔮.shiftOf S' (uOf (X := X) p)) (uOf (X := X) p (e y)) := by
    filter_upwards [hP, hvis, hvis'] with p a1 a2 a3 hp
    obtain ⟨P, hf, h1⟩ := a1 hp
    exact ⟨P, h1, P.famPar_eq, P.uOf_eq 𝔮 h0 hf hA (fun y hy h2 => hK.2 y hy (Or.inl h2)) (a2 hp) (a3 P.hq)⟩
  -- the values of the functions
  have hval : ∀ {p : X.Sp 0} (_ : X'.𝓕.famPar (X'.retr (𝔮.res p)) = 𝔮.parRes S S' (X.𝓕.famPar p)) (_ : ∀ y ∈ K, uOf (X := X') (X'.retr (𝔮.res p)) y = tShift (𝔮.shiftOf S' (uOf (X := X) p)) (uOf (X := X) p (e y))),
      (X'.𝓕.famPar (X'.retr (𝔮.res p)), uOf (X := X') (X'.retr (𝔮.res p))) ∈ 𝒰₀ → (𝔮.parRes S S' (X.𝓕.famPar p), fun x => tShift (𝔮.shiftOf S' (uOf (X := X) p)) (uOf (X := X) p (e x))) ∈ 𝒰₀ ∧
        𝔮.pullFun S S' l (X.𝓕.famPar p) (uOf p) = l (X'.𝓕.famPar (X'.retr (𝔮.res p))) (uOf (X'.retr (𝔮.res p))) := fun h1 h2 h3 => by
    rw [h1] at h3 ⊢
    exact ⟨hl.dom.congr h3 h2, (hl.eq_of_eqOn h3 h2).symm⟩
  have hc : X'.retr (𝔮.res X.center) = X'.center := by
    rw [𝔮.res_center S S']; exact X'.retr.apply_eq_self_of_mem_retract X'.center_mem
  obtain ⟨P₀, -, b1, b2⟩ := key.self_of_nhds X.center_mem
  obtain ⟨c1, c2⟩ := hval b1 b2 (by rw [hc]; exact hm)
  rw [hc] at c2
  refine ⟨m, e '' K, _, 𝔮.pullFun S S' l, G, hKe, hvis, 𝔮.levelSmoothOn_pullFun hl hA, c1, by rw [c2]; exact hG, ?_⟩
  have hU : ∀ᶠ q in 𝓝 X'.center, (X'.𝓕.famPar q, uOf q) ∈ 𝒰₀ := hl.dom.isOpen (SFT.Perturbation.Change.isFam_uOf X' hK X'.center_mem) hm
  filter_upwards [key, hR, ht.eventually hU] with p a1 a2 a3 hp
  obtain ⟨P, h1, h2, h3⟩ := a1 hp
  rw [(hval h2 h3 a3).2]
  exact P.reads 𝔮 hz hz' h1 (a2 P.hq)

end PreChart.Part

end SFT
