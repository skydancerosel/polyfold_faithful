import SFT.Perturbation.UniqueSurfacesOver
import SFT.Perturbation.UniqueSurfacesPar

/-!
# Two decompositions of the same shape with the same discs

Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3, step 3.

* `CutGluing.IsReal.post`: the image of a member under an isomorphism.
* `VaryGluing.GluingAt.mem_dom_of_core`: the points over a compact part of the core lie in the domain, if the constants are small.
* `JoinedFamily.CutData.Near`, `eventually_near`, `exists_near`: the conditions on the coordinates of the pieces, which hold near the centre.
* `JoinedFamily.Placed.const_eq`: the constants at the cut pairs.
* **`JoinedFamily.Placed.same_of_near`**: two decompositions of the same shape with the same discs have the same parameters of the pieces and the same gluing maps.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold SmallDiskStructure

noncomputable section

namespace SFT

open NodedSurface

section Gluing

variable {L : Type} {α : MarkedSurface L} {K : Type} [Fintype K] {β : K → MarkedSurface L} {F' : ∀ b, LocalFamily (β b)} {κ : (NodedSurface.sigma fun b => (β b).X).S → α.X.S}
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {F : LocalFamily α} {O : Set (P × F.𝔡.E)} {B : NodalDiscs α.X (P × F.𝔡.E) O} {τ₀ : P}

/-- **A member and an isomorphism of the surface which contains it.** -/
theorem CutGluing.IsReal.post {L : Type} {α : MarkedSurface L} {𝒟 : SmallDiskStructure α.X} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {O : Set W} {K : Type} [Finite K] {Z : K → NodalSurface 0}
    {κ : (NodedSurface.sigma Z).S → α.X.S} {B : NodalDiscs α.X W O} {hκ : IsCut α.X Z κ} {𝒟' : MultiDisks Z} {r₀ : ℝ} {w : W} {c : α.X.nodes → ℂ} {a' : MultiPar Z} {k' : ∀ b, AlmostComplexStructure E2 (Z b).S} {hk : ∀ b, (𝒟' b).AgreesOn (k' b)}
    {T : MarkedSurface L} {G : CutGluing B 𝒟 hκ 𝒟' r₀ w c a' k' hk T} {r₁ : ℝ} {N N' : NodedSurface} {ϑ : (𝒟'.glued a' hk).S → N.S} {f : T.X.S → N.S}
    (h : G.IsReal r₁ N ϑ f) (Ξ : N.Iso N') : G.IsReal r₁ N' (fun ζ => Ξ.φ (ϑ ζ)) fun s => Ξ.φ (f s) where
  inj := Ξ.φ.injective.comp h.inj
  hol x := Intertwines.comp (χ := Ξ.φ) (θ := f) (SFT.Perturbation.isLocalHolIso_iso Ξ (f x)).hol.self_of_nhds (h.hol x)
  map ζ hζ := congrArg Ξ.φ (h.map ζ hζ)
  nodes := by
    have h1 : Sym2.map (fun s => Ξ.φ (f s)) = Sym2.map Ξ.φ ∘ Sym2.map f := Sym2.map_comp
    rw [h1, image_comp, h.nodes]
    ext e; constructor
    · rintro ⟨_, ⟨p, p', x, h2, h3, h4, rfl⟩, rfl⟩; exact ⟨p, p', x, h2, h3, h4, rfl⟩
    · rintro ⟨p, p', x, h2, h3, h4, rfl⟩; exact ⟨_, ⟨p, p', x, h2, h3, h4, rfl⟩, rfl⟩
  marks l := by
    have h1 : (fun s => Ξ.φ (f s)) = Ξ.φ ∘ f := rfl
    rw [h1, image_comp, h.marks, ← image_comp]; rfl

/-- The gluing constants are small near the centre. -/
theorem _root_.GWMemoir.General.LocalFamily.eventually_gluingConst_lt {L : Type} {α : MarkedSurface L} (F : LocalFamily α) {η : ℝ} (hη : 0 < η) : ∀ᶠ u : F.Param in 𝓝 0, ∀ e, ‖gluingConst (u.1 e)‖ < η := eventually_all.2 fun e => by
  have h : Continuous fun u : F.Param => ‖gluingConst (u.1 e)‖ := (continuous_gluingConst.comp ((continuous_apply e).comp continuous_fst)).norm
  have h2 := h.tendsto 0
  rw [show ‖gluingConst ((0 : F.Param).1 e)‖ = 0 by rw [Prod.fst_zero, Pi.zero_apply, gluingConst_zero, norm_zero]] at h2
  exact h2.eventually (gt_mem_nhds hη)

theorem exists_norm_lt_of_eventually {κ : Type} [Finite κ] {P : (κ → ℂ) → Prop} (h : ∀ᶠ a in 𝓝 0, P a) : ∃ η > 0, ∀ a, (∀ e, ‖a e‖ < η) → P a := by
  have := Fintype.ofFinite κ
  obtain ⟨η, hη, h1⟩ := Metric.eventually_nhds_iff_ball.1 h
  exact ⟨η, hη, fun a ha => h1 a (mem_ball_zero_iff.2 ((pi_norm_lt_iff hη).2 ha))⟩

/-- The image of a set of pairs. -/
theorem image_pairs {S S' P X : Type} (f : S → S') (g : P → S) (A B : P → X → Prop) (C : X → Prop) :
    {e | ∃ p p', ∃ x, A p x ∧ B p' x ∧ C x ∧ e = s(f (g p), f (g p'))} = Sym2.map f '' {e | ∃ p p', ∃ x, A p x ∧ B p' x ∧ C x ∧ e = s(g p, g p')} := by
  ext e; constructor
  · rintro ⟨p, p', x, h1, h2, h3, rfl⟩; exact ⟨_, ⟨p, p', x, h1, h2, h3, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨p, p', x, h1, h2, h3, rfl⟩, rfl⟩; exact ⟨p, p', x, h1, h2, h3, rfl⟩

/-- **Points over a compact part of the core lie in the domain**, if the constants are small. -/
theorem VaryGluing.GluingAt.mem_dom_of_core {S : VaryGluing F B τ₀} {hκ : IsCut α.X (fun b => (β b).X) κ} {y : P × F.Param} {q : ∀ b, (F' b).O} {o : F.O} (G : S.GluingAt hκ y q o) (hd : hκ.IsDiscs F.𝒟 fun b => (F' b).𝒟)
    (hq : ∀ b e, (q b).1.1 e = y.2.1 (hκ.nodeMap b e)) (hin : ∀ x ∈ IsCut.inner κ hκ, ∀ ζ, (B.Γ x).G ((y.1, y.2.2), ζ) = ζ) {C : Set α.X.S} {η : ℝ} (hη : ∀ p ∈ C, ∀ x, p ∈ F.𝒟.disk x 1 → η ≤ ‖B.coord F.𝒟 (y.1, y.2.2) x p‖)
    (h1 : ∀ e, ‖gluingConst (y.2.1 e)‖ < η) {r₁ : ℝ} (h2 : ∀ x ∉ IsCut.inner κ hκ, ‖gluingConst (y.2.1 (nodeOf x))‖ < r₁ * η) (hr : 0 ≤ r₁) {p : (NodedSurface.sigma fun b => (β b).X).S} (hp : κ p ∈ C) : memberProj F' q p ∈ VaryGluing.GluingAt.Dom G r₁ := by
  refine CutGluing.mem_dom G (fun x h0 hx => ?_) (fun x hx hc h => (h2 x hx).trans_le (mul_le_mul_of_nonneg_left (hη _ hp x h) hr)) hd
  have h3 : ((F' p.1).c .exponential (q p.1)).at' x = gluingConst (y.2.1 (nodeOf (hκ.pt p.1 x))) := by
    refine (show _ = gluingConst ((q p.1).1.1 (nodeOf x)) from rfl).trans ?_
    rw [hq, hκ.nodeMap_nodeOf]
  have h4 : ‖F.𝒟.chart (hκ.pt p.1 x) (κ p)‖ ≤ ‖gluingConst (y.2.1 (nodeOf (hκ.pt p.1 x)))‖ := by
    have h := hx.2
    rw [(hd p.1 x).1 p.2, h3] at h; exact h
  have h5 : κ p ∈ F.𝒟.disk (hκ.pt p.1 x) 1 := ⟨((hd p.1 x).2.1 p.2).1 hx.1, by
    refine h4.trans_lt ?_
    rw [← h3]; exact ((F' p.1).c .exponential (q p.1)).norm_lt x⟩
  have h6 := hη _ hp _ h5
  rw [show B.coord F.𝒟 (y.1, y.2.2) (hκ.pt p.1 x) (κ p) = F.𝒟.chart (hκ.pt p.1 x) (κ p) from hin _ ((IsCut.mem_inner hκ).2 ⟨p.1, x, rfl⟩) _] at h6
  exact absurd (h6.trans h4) (not_le.2 (h1 _))

end Gluing

open SFT.Perturbation ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}
  {p : Building H 3 (δ.δ 0).δ} [p.Partition] {Xb : p.floorPieces → ChartData δ} {Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)}
  {ρ : EndStraightening H} {L L' : ℝ} {d d' : p.floorPieces → DiscFam δ} {β β' : p.floorPieces → Building H 3 (δ.δ 0).δ} {α α' : Building H 3 (δ.δ 0).δ}
  {Λ₀ : Type} [NormedAddCommGroup Λ₀] [NormedSpace ℝ Λ₀] [FiniteDimensional ℝ Λ₀]
  {q q' : ∀ b, (Xb b).Sp 0} {hq : ∀ b, q b ∈ (Xb b).O} {hq' : ∀ b, q' b ∈ (Xb b).O}

namespace JoinedFamily

variable {D : JoinedDomain (fun b => (Xb b).B) (Joined Φb)} {𝓙 : JoinedFamily D} {tr : ∀ b, PieceTransition (Xb b) (𝓙.𝓕' b)}
  {G : (Σ b, (NodedSurface.sigma (Xb b).Y).S) → Λ₀ × ℂ → ℂ} {l₀ : Λ₀}

/-- The coordinates of the pieces of `W_i` and the gluing parameters at its cut pairs. -/
abbrev CutCoord (𝓙 : JoinedFamily D) (Λ₀ : Type) [NormedAddCommGroup Λ₀] [NormedSpace ℝ Λ₀] (i : D.I₀) : Type := CutPar Λ₀ Xb × ((∀ k : 𝓙.Idx i, ((𝓙.𝓕' k.b).T.F k.c).Param) × ((𝓙.cut i).CutNode → ℂ))

/-- The parameter in the family of `W_i`. -/
def CutData.glueParam {i : D.I₀} (C : 𝓙.CutData tr G l₀ i) (z : 𝓙.CutCoord Λ₀ i) : (𝓙.𝓕.T.F i).Param := C.equiv.symm z.2

/-- **The conditions on the coordinates**, for a neighbourhood `𝒲` of the centre and a neighbourhood `V` of `0` in the parameters of the family. -/
structure CutData.Near {i : D.I₀} (C : 𝓙.CutData tr G l₀ i) (𝒲 : Set (𝓙.CutCoord Λ₀ i)) (V : Set (𝓙.𝓕.T.F i).Param) (z : 𝓙.CutCoord Λ₀ i) : Prop where
  mem : z ∈ 𝒲
  glue : ∀ q : ∀ k : 𝓙.Idx i, ((𝓙.𝓕' k.b).T.F k.c).O, (∀ k, (q k).1 = z.2.1 k) → (∀ t : C.cmp.T, ∀ p ∈ C.cmp.C t, ∀ x, p ∈ (𝓙.𝓕.T.F i).𝒟.disk x 1 → C.cmp.η ≤ ‖C.discs.B.coord (𝓙.𝓕.T.F i).𝒟 (z.1, (C.glueParam z).2) x p‖) ∧
    Nonempty (C.S.GluingAt (𝓙.cut i) (z.1, C.glueParam z) q (C.S.o (z.1, C.S.A (z.1, C.glueParam z))))
  good : Placed.Good tr G l₀ C (z.1, (C.glueParam z).2)
  back : C.back (z.1, C.S.A (z.1, C.glueParam z)) = C.glueParam z
  param : C.S.A (z.1, C.glueParam z) ∈ V
  small : ∀ e, ‖gluingConst ((C.glueParam z).1 e)‖ < C.cmp.η

theorem CutData.continuous_glueParam {i : D.I₀} (C : 𝓙.CutData tr G l₀ i) : Continuous C.glueParam := C.equiv.symm.continuous.comp continuous_snd

theorem CutData.glueParam_zero {i : D.I₀} (C : 𝓙.CutData tr G l₀ i) (τ : CutPar Λ₀ Xb) : C.glueParam (τ, 0) = 0 := map_zero C.equiv.symm

theorem CutData.tendsto_glueParam {i : D.I₀} (C : 𝓙.CutData tr G l₀ i) : Tendsto C.glueParam (𝓝 ((l₀, 0), 0)) (𝓝 0) := C.continuous_glueParam.tendsto' _ _ (C.glueParam_zero _)

theorem CutData.tendsto_param {i : D.I₀} (C : 𝓙.CutData tr G l₀ i) : Tendsto (fun z : 𝓙.CutCoord Λ₀ i => (z.1, C.glueParam z)) (𝓝 ((l₀, 0), 0)) (𝓝 ((l₀, 0), 0)) :=
  (continuous_fst.prodMk C.continuous_glueParam).tendsto' _ _ (Prod.ext rfl (C.glueParam_zero _))

theorem CutData.tendsto_disc {i : D.I₀} (C : 𝓙.CutData tr G l₀ i) : Tendsto (fun z : 𝓙.CutCoord Λ₀ i => (z.1, (C.glueParam z).2)) (𝓝 ((l₀, 0), 0)) (𝓝 ((l₀, 0), 0)) :=
  (continuous_fst.prodMk (continuous_snd.comp C.continuous_glueParam)).tendsto' _ _ (Prod.ext rfl (show (C.glueParam ((l₀, 0), 0)).2 = 0 from congrArg Prod.snd (C.glueParam_zero _)))

theorem CutData.tendsto_member {i : D.I₀} (C : 𝓙.CutData tr G l₀ i) : Tendsto (fun z : 𝓙.CutCoord Λ₀ i => C.S.A (z.1, C.glueParam z)) (𝓝 ((l₀, 0), 0)) (𝓝 0) :=
  (continuous_snd.tendsto (((l₀, 0), 0) : CutPar Λ₀ Xb × (𝓙.𝓕.T.F i).Param)).comp (C.S.tendsto_A.comp C.tendsto_param)

set_option maxHeartbeats 1000000 in
theorem CutData.eventually_near {i : D.I₀} (C : 𝓙.CutData tr G l₀ i) {𝒲 : Set (𝓙.CutCoord Λ₀ i)} (h𝒲 : 𝒲 ∈ 𝓝 ((l₀, 0), 0)) {V : Set (𝓙.𝓕.T.F i).Param} (hV : V ∈ 𝓝 0) : ∀ᶠ z in 𝓝 ((l₀, 0), 0), C.Near 𝒲 V z := by
  have t1 := C.tendsto_param
  have t2 := C.tendsto_disc
  have t3 := C.tendsto_member
  have h1 := C.tendsto_glueParam.eventually (LocalFamily.eventually_gluingConst_lt (𝓙.𝓕.T.F i) C.cmp.η_pos)
  filter_upwards [h𝒲, C.cmp.glue, t2.eventually (Placed.eventually_good C), t1.eventually C.S.A_left, t3.eventually hV, h1] with z a1 a2 a3 a4 a5 a6
  refine ⟨a1, fun q hq => ?_, a3, a4, a5, a6⟩
  obtain ⟨-, -, b1, b2, -⟩ := a2 _ rfl q hq
  exact ⟨b1, ⟨b2⟩⟩

/-- The coordinates of all pieces near the centre satisfy the conditions. -/
theorem exists_near (C : ∀ i, 𝓙.CutData tr G l₀ i) {𝒲 : ∀ i, Set (𝓙.CutCoord Λ₀ i)} (h𝒲 : ∀ i, 𝒲 i ∈ 𝓝 ((l₀, 0), 0)) {V : ∀ i, Set (𝓙.𝓕.T.F i).Param} (hV : ∀ i, V i ∈ 𝓝 0) :
    ∃ C₀ ∈ 𝓝 l₀, ∃ U : ∀ b, Set ((Xb b).Sp 0), (∀ b, U b ∈ 𝓝 (Xb b).center) ∧ ∃ η > 0, ∀ l ∈ C₀, ∀ q : ∀ b, (Xb b).Sp 0, (∀ b, q b ∈ U b) → ∀ i, ∀ a : (𝓙.cut i).CutNode → ℂ, (∀ e, ‖a e‖ < η) →
      (C i).Near (𝒲 i) (V i) ((l, fun b => (Xb b).𝓕.famPar (q b)), (fun k => (𝓙.idxParam tr q i k).1, a)) := by
  let c₀ : ∀ b, (Xb b).Sp 0 := fun b => (Xb b).center
  have t1 : ∀ b, Tendsto (fun q : ∀ b, (Xb b).Sp 0 => (Xb b).𝓕.famPar (q b)) (𝓝 c₀) (𝓝 0) := fun b => by
    have h : Tendsto (fun q : (Xb b).Sp 0 => (Xb b).𝓕.famPar q) (𝓝 (Xb b).center) (𝓝 0) := tendsto_pi_nhds.2 fun c => (Xb b).𝓕.tendsto_famPar (hB := (Xb b).hB) (Xb b).v₀ c
    exact h.comp ((continuous_apply b).tendsto c₀)
  have t2 : ∀ i (k : 𝓙.Idx i), Tendsto (fun q : ∀ b, (Xb b).Sp 0 => (𝓙.idxParam tr q i k).1) (𝓝 c₀) (𝓝 0) := fun i k => by
    have h := ((tr k.b).smooth_μ k.c).self_of_nhds.continuousAt.tendsto
    rw [(tr k.b).μ_zero k.c] at h
    exact h.comp (((continuous_apply k.c).tendsto _).comp (t1 k.b))
  have key : ∀ᶠ w : (Λ₀ × ∀ b, (Xb b).Sp 0) × ℝ in (𝓝 l₀ ×ˢ 𝓝 c₀) ×ˢ 𝓝[>] 0, 0 < w.2 ∧ ∀ i, ∀ a : (𝓙.cut i).CutNode → ℂ, (∀ e, ‖a e‖ < w.2) → (C i).Near (𝒲 i) (V i) ((w.1.1, fun b => (Xb b).𝓕.famPar (w.1.2 b)), (fun k => (𝓙.idxParam tr w.1.2 i k).1, a)) := by
    refine ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).prod_inr _).and (eventually_all.2 fun i => ?_)
    have h1 := (C i).eventually_near (h𝒲 i) (hV i)
    rw [nhds_prod_eq, nhds_prod_eq, eventually_prod_iff] at h1
    obtain ⟨pa, ha, pb, hb, h2⟩ := h1
    rw [show ((0 : (∀ k : 𝓙.Idx i, ((𝓙.𝓕' k.b).T.F k.c).Param) × ((𝓙.cut i).CutNode → ℂ))) = (0, 0) from rfl, nhds_prod_eq, eventually_prod_iff] at hb
    obtain ⟨pc, hc, pd, hd, h3⟩ := hb
    have : Finite (𝓙.cut i).CutNode := (inferInstance : Finite (IsCut.CutNode (𝓙.isCut i)))
    obtain ⟨η, hη, h4⟩ := exists_norm_lt_of_eventually hd
    have t3 : Tendsto (fun w : Λ₀ × ∀ b, (Xb b).Sp 0 => (w.1, fun b => (Xb b).𝓕.famPar (w.2 b))) (𝓝 l₀ ×ˢ 𝓝 c₀) (𝓝 l₀ ×ˢ 𝓝 0) := tendsto_fst.prodMk ((tendsto_pi_nhds.2 t1).comp tendsto_snd)
    have t4 : Tendsto (fun w : Λ₀ × ∀ b, (Xb b).Sp 0 => fun k => (𝓙.idxParam tr w.2 i k).1) (𝓝 l₀ ×ˢ 𝓝 c₀) (𝓝 0) := (tendsto_pi_nhds.2 (t2 i)).comp tendsto_snd
    filter_upwards [((t3.eventually ha).and (t4.eventually hc)).prod_inl _, (show ∀ᶠ e : ℝ in 𝓝[>] 0, e ∈ Ioo 0 η from Ioo_mem_nhdsGT hη).prod_inr _] with w h5 h6 a h7
    exact h2 h5.1 (h3 h5.2 (h4 a fun e => (h7 e).trans h6.2))
  obtain ⟨pa, ha, pb, hb, h1⟩ := eventually_prod_iff.1 key
  obtain ⟨pc, hc, pd, hd, h2⟩ := eventually_prod_iff.1 ha
  obtain ⟨η, hη⟩ := hb.exists
  rw [nhds_pi] at hd
  obtain ⟨I, -, t, ht, hsub⟩ := Filter.mem_pi.1 hd
  refine ⟨_, hc, t, ht, η, (h1 (h2 hc.self_of_nhds (mem_of_mem_nhds (nhds_pi (a := c₀) ▸ hd))) hη).1, fun l hl q hq i a ha' => ?_⟩
  exact (h1 (h2 hl (hsub fun b _ => hq b)) hη).2 i a ha'

namespace Placed

variable {𝔡 : Decomposition ρ L d β α} {Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))} {M : ℝ} {l : Λ₀} {ε : ℝ}

/-- The parameters of `W_i` restrict to those of the pieces. -/
theorem glueParam_inner (Pl : 𝓙.Placed tr 𝔡 Ψ M G l ε) {i : D.I₀} (C : 𝓙.CutData tr G l₀ i) (a : (𝓙.cut i).CutNode → ℂ) (k : 𝓙.Idx i) (e : (𝓙.surf i k).nodes) :
    (𝓙.idxParam tr q i k).1.1 e = (C.glueParam (Pl.coord i a)).1 ((𝓙.cut i).nodeMap k e) := by
  have h : C.equiv (C.glueParam (Pl.coord i a)) = (Pl.coord i a).2 := C.equiv.apply_symm_apply _
  exact (congrFun (congrArg Prod.fst (congrFun (congrArg Prod.fst h) k)) e).symm

theorem glueParam_cut (Pl : 𝓙.Placed tr 𝔡 Ψ M G l ε) {i : D.I₀} (C : 𝓙.CutData tr G l₀ i) (a : (𝓙.cut i).CutNode → ℂ) {x : nodalPts (D.W i)} (hx : x ∉ IsCut.inner _ (𝓙.cut i)) :
    (C.glueParam (Pl.coord i a)).1 (nodeOf x) = a (IsCut.cutNode (𝓙.cut i) hx) := by
  have h : C.equiv (C.glueParam (Pl.coord i a)) = (Pl.coord i a).2 := C.equiv.apply_symm_apply _
  exact congrFun (congrArg Prod.snd h) (IsCut.cutNode (𝓙.cut i) hx)

/-- The constant at a cut pair in the coordinates of `W_i`. -/
theorem const_eq (Pl : 𝓙.Placed tr 𝔡 Ψ M G l ε) {i : D.I₀} (C : 𝓙.CutData tr G l₀ i) {a : (𝓙.cut i).CutNode → ℂ} (ha : Pl.IsConst i a) (hM : 0 < M) {x : nodalPts (D.W i)} (hx : x ∉ IsCut.inner _ (𝓙.cut i)) :
    (gluingConst ((C.glueParam (Pl.coord i a)).1 (nodeOf x)) = 0 ↔ 𝔡.𝔓.c (D.endOf Ψ i x) = 0) ∧ ‖𝔡.𝔓.c (D.endOf Ψ i x)‖ = ‖gluingConst ((C.glueParam (Pl.coord i a)).1 (nodeOf x))‖ * M ^ 2 := by
  have hu : ∀ e, ‖Pl.υ e * (M : ℂ)‖ = M := fun e => by rw [norm_mul, Pl.germ.1, one_mul, Complex.norm_real, Real.norm_of_nonneg hM.le]
  have h1 : 𝔡.𝔓.c (D.endOf Ψ i x) = gluingConst ((C.glueParam (Pl.coord i a)).1 (nodeOf x)) * (Pl.υ (D.pre ⟨i, x.1⟩) * M * (Pl.υ (D.pre ⟨i, (partner x).1⟩) * M)) := by
    rw [Pl.glueParam_cut C a hx]; exact ha x hx
  have h2 : ‖𝔡.𝔓.c (D.endOf Ψ i x)‖ = ‖gluingConst ((C.glueParam (Pl.coord i a)).1 (nodeOf x))‖ * M ^ 2 := by rw [h1, norm_mul, norm_mul, hu, hu, sq]
  refine ⟨?_, h2⟩
  rw [← norm_eq_zero, ← norm_eq_zero (a := 𝔡.𝔓.c _), h2, mul_eq_zero, or_iff_left (pow_pos hM 2).ne']

/-- The surfaces which are glued from the pieces over `W_i`. -/
abbrev GluedOver (Pl : 𝓙.Placed tr 𝔡 Ψ M G l ε) {i : D.I₀} (C : 𝓙.CutData tr G l₀ i) (a : (𝓙.cut i).CutNode → ℂ) : Type :=
  C.S.GluingAt (𝓙.cut i) ((Pl.coord i a).1, C.glueParam (Pl.coord i a)) (𝓙.idxParam tr q i) (C.S.o ((Pl.coord i a).1, C.S.A ((Pl.coord i a).1, C.glueParam (Pl.coord i a))))

/-- **The pieces over `W_i` form a member of the family**, with its nodes and its image. -/
theorem real (Pl : 𝓙.Placed tr 𝔡 Ψ M G l ε) (hε : ε ≤ 1) {i : D.I₀} (C : 𝓙.CutData tr G l₀ i) (hM₀ : C.discs.M₀ ≤ M) (hM : 1 ≤ M * C.S.r) {a : (𝓙.cut i).CutNode → ℂ} (ha : Pl.IsConst i a) {𝒲 : Set (𝓙.CutCoord Λ₀ i)} {V : Set (𝓙.𝓕.T.F i).Param}
    (hn : C.Near 𝒲 V (Pl.coord i a)) (Gl : Pl.GluedOver C a) : ∃ f, CutGluing.IsReal Gl (𝔡.r / M) α.dom (fun ζ => 𝔡.Θ (𝓙.place Pl.θ i ζ)) f ∧ range f = Pl.imageOver i :=
  Pl.exists_isReal hε i C ha rfl hn.good hM₀ hM Gl

/-- The points over the compact parts of the test lie in the domain. -/
theorem mem_Dom_test (Pl : 𝓙.Placed tr 𝔡 Ψ M G l ε) {i : D.I₀} (C : 𝓙.CutData tr G l₀ i) (hM : 0 < M) (hε : ε ≤ M * C.cmp.η) {a : (𝓙.cut i).CutNode → ℂ} (ha : Pl.IsConst i a) {𝒲 : Set (𝓙.CutCoord Λ₀ i)} {V : Set (𝓙.𝓕.T.F i).Param}
    (hn : C.Near 𝒲 V (Pl.coord i a)) (Gl : Pl.GluedOver C a) (t : C.cmp.T) {P : (NodedSurface.sigma fun k : 𝓙.Idx i => (𝓙.piece i k).X).S} (hP : 𝓙.cutMap i P ∈ C.cmp.C t) : memberProj (fun k : 𝓙.Idx i => (𝓙.𝓕' k.b).T.F k.c) (𝓙.idxParam tr q i) P ∈ VaryGluing.GluingAt.Dom Gl (𝔡.r / M) := by
  refine VaryGluing.GluingAt.mem_dom_of_core Gl (𝓙.isDiscs i) (Pl.glueParam_inner C a) (fun x hx ζ => C.discs.inner x hx _ hn.good.1 ζ) (C := C.cmp.C t) (η := C.cmp.η) ((hn.glue _ fun k => rfl).1 t) hn.small (fun x hx => ?_) (div_nonneg 𝔡.r_pos.le hM.le) hP
  have h1 : D.endOf Ψ i x ∈ 𝔡.𝔓.A := (Pl.adapted.mem _ (𝓙.pre_mem hx)).2 ⟨_, 𝓙.pre_mem (𝓙.partner_notMem_inner hx), 𝓙.joined_pre hx⟩
  have h2 := Pl.long _ h1
  rw [(Pl.const_eq C ha hM hx).2] at h2
  have hr0 := 𝔡.r_pos
  have h3 : ε * 𝔡.r ^ 2 ≤ M * C.cmp.η * 𝔡.r := (mul_le_mul_of_nonneg_right hε (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left (by nlinarith [𝔡.r_lt]) (mul_pos hM C.cmp.η_pos).le)
  rw [div_mul_eq_mul_div, lt_div_iff₀ hM]
  have h4 := h2.trans_le h3
  refine lt_of_mul_lt_mul_right (a := M) ?_ hM.le
  calc _ = ‖gluingConst ((C.glueParam (Pl.coord i a)).1 (nodeOf x))‖ * M ^ 2 := by ring
    _ < M * C.cmp.η * 𝔡.r := h4
    _ = 𝔡.r * C.cmp.η * M := by ring

variable {𝔡' : Decomposition ρ L' d' β' α'} {Ψ' : ∀ b, Building.Iso (β' b) ((Xb b).glued (q' b) (hq' b))}

set_option maxHeartbeats 1000000 in
/-- The pieces over `W_i` in an isomorphic building. -/
theorem real_post (Pl : 𝓙.Placed tr 𝔡 Ψ M G l ε) (hε : ε ≤ 1) (Ξ : Building.Iso α α') {i : D.I₀} (C : 𝓙.CutData tr G l₀ i) (hM₀ : C.discs.M₀ ≤ M) (hM : 1 ≤ M * C.S.r) {a : (𝓙.cut i).CutNode → ℂ} (ha : Pl.IsConst i a) {𝒲 : Set (𝓙.CutCoord Λ₀ i)} {V : Set (𝓙.𝓕.T.F i).Param}
    (hn : C.Near 𝒲 V (Pl.coord i a)) (Gl : Pl.GluedOver C a) : ∃ f, CutGluing.IsReal Gl (𝔡.r / M) α'.dom (fun ζ => Ξ.φ.φ (𝔡.Θ (𝓙.place Pl.θ i ζ))) f ∧ range f = Ξ.φ.φ '' Pl.imageOver i := by
  obtain ⟨g, g1, g2⟩ := Pl.real hε C hM₀ hM ha hn Gl
  refine ⟨fun s => Ξ.φ.φ (g s), CutGluing.IsReal.post g1 Ξ.φ, ?_⟩
  rw [← g2, ← range_comp]; rfl

set_option maxHeartbeats 1000000 in
/-- **One component `W_i`**: the members agree, and the gluing maps agree if the coordinates do. -/
theorem member_eq (Pl : 𝓙.Placed tr 𝔡 Ψ M G l ε) (Pl' : 𝓙.Placed tr 𝔡' Ψ' M G l ε) {Ξ : Building.Iso α α'} (h : 𝔡.SameShape 𝔡' Ξ Ψ Ψ') {i : D.I₀} (C : 𝓙.CutData tr G l₀ i) (hMp : 0 < M) (hM₀ : C.discs.M₀ ≤ M) (hM : 1 ≤ M * C.S.r) (hε : ε ≤ 1) (hεη : ε ≤ M * C.cmp.η)
    {𝒲 : Set (𝓙.CutCoord Λ₀ i)} (h𝒲 : C.cmp.IsUniq 𝒲) {V : Set (𝓙.𝓕.T.F i).Param} {a a' : (𝓙.cut i).CutNode → ℂ} (ha : Pl.IsConst i a) (ha' : Pl'.IsConst i a') (hn : C.Near 𝒲 V (Pl.coord i a)) (hn' : C.Near 𝒲 V (Pl'.coord i a'))
    (ht : ∀ t : C.cmp.T, ∃ P P', 𝓙.cutMap i P ∈ C.cmp.C t ∧ 𝓙.cutMap i P' ∈ C.cmp.C t ∧ Ξ.φ.φ (Pl.pt i P) = Pl'.pt i P') (hR : Ξ.φ.φ '' Pl.imageOver i = Pl'.imageOver i)
    (hN : Sym2.map Ξ.φ.φ '' Pl.nodesOver i (C.glueParam (Pl.coord i a)) = Pl'.nodesOver i (C.glueParam (Pl'.coord i a'))) :
    C.S.A ((Pl.coord i a).1, C.glueParam (Pl.coord i a)) = C.S.A ((Pl'.coord i a').1, C.glueParam (Pl'.coord i a')) ∧ (Pl.coord i a = Pl'.coord i a' → ∀ P, (∀ Gl : Pl.GluedOver C a, memberProj (fun k : 𝓙.Idx i => (𝓙.𝓕' k.b).T.F k.c) (𝓙.idxParam tr q i) P ∈ VaryGluing.GluingAt.Dom Gl (𝔡.r / M)) →
      (∀ Gl : Pl'.GluedOver C a', memberProj (fun k : 𝓙.Idx i => (𝓙.𝓕' k.b).T.F k.c) (𝓙.idxParam tr q' i) P ∈ VaryGluing.GluingAt.Dom Gl (𝔡'.r / M)) → Ξ.φ.φ (Pl.pt i P) = Pl'.pt i P) := by
  choose P P' e1 e2 e3 using ht
  refine h𝒲 (Pl.coord i a) hn.mem (Pl'.coord i a') hn'.mem (C.glueParam (Pl.coord i a)) (C.glueParam (Pl'.coord i a')) rfl rfl (𝓙.idxParam tr q i) (𝓙.idxParam tr q' i) (fun _ => rfl) (fun _ => rfl) α'.dom
    (fun ζ => Ξ.φ.φ (𝔡.Θ (𝓙.place Pl.θ i ζ))) (fun ζ => 𝔡'.Θ (𝓙.place Pl'.θ i ζ)) (Pl'.imageOver i) (𝔡.r / M) (𝔡'.r / M) (fun G₁ => ?_) (fun G₁ => Pl'.real hε C hM₀ hM ha' hn' G₁) ?_ (fun s => Pl.marks_eq Pl' h i s) fun t => ?_
  · rw [← hR]; exact Pl.real_post hε Ξ C hM₀ hM ha hn G₁
  · refine Eq.trans ?_ hN
    refine Eq.trans ?_ (image_pairs (Ξ.φ.φ) (Pl.pt i) (fun P (x : nodalPts (D.W i)) => 𝓙.cutMap i P = x.1) (fun P x => 𝓙.cutMap i P = (partner x).1) fun x => gluingConst ((C.glueParam (Pl.coord i a)).1 (nodeOf x)) = 0)
    rfl
  · exact ⟨P t, P' t, e1 t, e2 t, e3 t, fun G₁ => Pl.mem_Dom_test C hMp hεη ha hn G₁ t (e1 t), fun G₁ => Pl'.mem_Dom_test C hMp hεη ha' hn' G₁ t (e2 t)⟩

set_option maxHeartbeats 1000000 in
/-- **Two decompositions of the same shape with the same discs have the same pieces**, near the centre: the members of the families of the `W_i` agree, hence the parameters of the pieces, and then the gluing maps. The test points `ht` are common points of the images. -/
theorem same_of_near (Pl : 𝓙.Placed tr 𝔡 Ψ M G l ε) (Pl' : 𝓙.Placed tr 𝔡' Ψ' M G l ε) {Ξ : Building.Iso α α'} (h : 𝔡.SameShape 𝔡' Ξ Ψ Ψ') {N : ∀ b, ∀ y : (β b).dom.S, Set (CoordAt (β b).dom y)} {N' : ∀ b, ∀ y : (β' b).dom.S, Set (CoordAt (β' b).dom y)}
    (hE : 𝔡.IsExact N) (hE' : 𝔡'.IsExact N') (hβ : ∀ b, (β b).data.top = 0) (hβ' : ∀ b, (β' b).data.top = 0) (C : ∀ i, 𝓙.CutData tr G l₀ i) (hMp : 0 < M) (hM₀ : ∀ i, (C i).discs.M₀ ≤ M) (hM : ∀ i, 1 ≤ M * (C i).S.r) (hε : ε ≤ 1) (hεη : ∀ i, ε ≤ M * (C i).cmp.η)
    {𝒲 : ∀ i, Set (𝓙.CutCoord Λ₀ i)} (h𝒲 : ∀ i, (C i).cmp.IsUniq (𝒲 i)) {V : Set (∀ i, (𝓙.𝓕.T.F i).Param)} {Vi : ∀ i, Set (𝓙.𝓕.T.F i).Param} (hV : ∀ A, (∀ i, A i ∈ Vi i) → A ∈ V) {W : Set (∀ b, ParOf (Xb b))}
    (hu : ∀ o ∈ W, ∀ o' ∈ W, ∀ A ∈ V, piecePar C ((l, o), A) = o → piecePar C ((l, o'), A) = o' → o = o') (hW : (fun b => (Xb b).𝓕.famPar (q b)) ∈ W) (hW' : (fun b => (Xb b).𝓕.famPar (q' b)) ∈ W)
    (hκ : ∀ b c, (tr b).κ c ((tr b).μ c ((Xb b).𝓕.famPar (q b) c)).1 = (Xb b).𝓕.famPar (q b) c) (hκ' : ∀ b c, (tr b).κ c ((tr b).μ c ((Xb b).𝓕.famPar (q' b) c)).1 = (Xb b).𝓕.famPar (q' b) c)
    {a a' : ∀ i, (𝓙.cut i).CutNode → ℂ} (ha : ∀ i, Pl.IsConst i (a i)) (ha' : ∀ i, Pl'.IsConst i (a' i)) (hn : ∀ i, (C i).Near (𝒲 i) (Vi i) (Pl.coord i (a i))) (hn' : ∀ i, (C i).Near (𝒲 i) (Vi i) (Pl'.coord i (a' i)))
    (ht : ∀ i, ∀ t : (C i).cmp.T, ∃ P P', 𝓙.cutMap i P ∈ (C i).cmp.C t ∧ 𝓙.cutMap i P' ∈ (C i).cmp.C t ∧ Ξ.φ.φ (Pl.pt i P) = Pl'.pt i P') (hm : ∀ i, ∃ t ∈ Pl.imageOver i, Ξ.φ.φ t ∈ Pl'.imageOver i) :
    (∀ b, (Xb b).𝓕.famPar (q b) = (Xb b).𝓕.famPar (q' b)) ∧ ∀ i P, (∀ Gl : Pl.GluedOver (C i) (a i), memberProj (fun k : 𝓙.Idx i => (𝓙.𝓕' k.b).T.F k.c) (𝓙.idxParam tr q i) P ∈ VaryGluing.GluingAt.Dom Gl (𝔡.r / M)) →
      (∀ Gl : Pl'.GluedOver (C i) (a' i), memberProj (fun k : 𝓙.Idx i => (𝓙.𝓕' k.b).T.F k.c) (𝓙.idxParam tr q' i) P ∈ VaryGluing.GluingAt.Dom Gl (𝔡'.r / M)) → Ξ.φ.φ (Pl.pt i P) = Pl'.pt i P := by
  have Gl := fun i => ((hn i).glue _ fun k => rfl).2.some
  have Gl' := fun i => ((hn' i).glue _ fun k => rfl).2.some
  choose f h1 h2 using fun i => Pl.real hε (C i) (hM₀ i) (hM i) (ha i) (hn i) (Gl i)
  choose f' h1' h2' using fun i => Pl'.real hε (C i) (hM₀ i) (hM i) (ha' i) (hn' i) (Gl' i)
  have key := Pl.imageOver_eq Pl' h hE hE' hβ hβ' (fun i => (C i).glueParam (Pl.coord i (a i))) (fun i => (C i).glueParam (Pl'.coord i (a' i))) (fun i => Pl.glueParam_inner (C i) (a i)) (fun i => Pl'.glueParam_inner (C i) (a' i))
    (fun i x hx => (Pl.const_eq (C i) (ha i) hMp hx).1) (fun i x hx => (Pl'.const_eq (C i) (ha' i) hMp hx).1) (fun i => (h1 i).inj) (fun i => (h1' i).inj) (fun i => (h1 i).hol) (fun i => (h1' i).hol) h2 h2' (fun i => (h1 i).nodes) (fun i => (h1' i).nodes) hm
  have main := fun i => Pl.member_eq Pl' h (C i) hMp (hM₀ i) (hM i) hε (hεη i) (h𝒲 i) (ha i) (ha' i) (hn i) (hn' i) (ht i) (key i).1 (key i).2
  let A : ∀ i, (𝓙.𝓕.T.F i).Param := fun i => (C i).S.A ((Pl.coord i (a i)).1, (C i).glueParam (Pl.coord i (a i)))
  have e1 : piecePar C ((l, fun b => (Xb b).𝓕.famPar (q b)), A) = fun b => (Xb b).𝓕.famPar (q b) := piecePar_eq C hκ fun i => (hn i).back
  have e2 : piecePar C ((l, fun b => (Xb b).𝓕.famPar (q' b)), A) = fun b => (Xb b).𝓕.famPar (q' b) := piecePar_eq C hκ' (a := a') fun i => by
    rw [show A i = _ from (main i).1]; exact (hn' i).back
  have e3 := hu _ hW _ hW' A (hV A fun i => (hn i).param) e1 e2
  refine ⟨fun b => congrFun e3 b, fun i P hP hP' => (main i).2 ?_ P hP hP'⟩
  -- the coordinates agree
  have e4 : (Pl.coord i (a i)).1 = (Pl'.coord i (a' i)).1 := congrArg (Prod.mk l) e3
  refine Prod.ext e4 ((C i).equiv.symm.injective ?_)
  change (C i).glueParam (Pl.coord i (a i)) = (C i).glueParam (Pl'.coord i (a' i))
  rw [← (hn i).back, ← (hn' i).back, ← (main i).1, e4]

end Placed

end JoinedFamily

end SFT
