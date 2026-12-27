import SFT.Building.StraightenNodeConst
import SFT.Building.StraightenPieceVal
import SFT.Building.TransitionNodes

/-!
# The nodes inside the floors after a change of the coordinates at the other nodes

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8, 10 and 12.1; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6.

Let `A` be a set of nodes of `Y_c` at which `h_x = z_x`.

* `partVal`: the glued map, shifted, on the surface which is glued only at the nodes in `A`, with the constants `c(b_x)`; `eventually_partVal_eq`: it is the map `u_z` near the points which are not nodal; `surfScAt_partVal`.
* **`exists_partNode`**: at a node `x` in `A` inside a floor this map has the coordinates `(b_x, v, h)`, with sc-smooth `v`, `h ∈ H^{3,δ}`, in `z = (τ, p)`, near `a = 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff glLength glTwist)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Fintype I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P F₀ : Set (NodedSurface.sigma Y).S}
  {𝓕 : BuildingFamily B P F₀} {L : BaseLoops B N} {β β' : ℝ → ℝ} {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {c : I} {OΛ : Set (Λ × (𝓕.T.F c).𝔡.E)}
  {D : NodalDiscs (Y c) (Λ × (𝓕.T.F c).𝔡.E) OΛ} {τ₀ : Λ}

variable (L β) in
/-- **The glued map on the surface which is glued at the nodes in `A`**, shifted by the height of the floor `i`. -/
def partVal (S : VaryGluing (𝓕.T.F c) D τ₀) (A : Set (Y c).nodes) (i : Fin (B.top + 1)) (z : Λ × (𝓕.PSp N hB) 0) (q : (Y c).S) : Tgt N :=
  tShift (-gluedShift z.2.1.1 i) (vecGlue (𝓕.T.F c).𝒟 ((𝓕.T.F c).c .exponential (S.o (splitPar 𝓕 c z))) β (fun y => shiftedMap 𝓕.𝔅 L z.2.1 ⟨c, y⟩)
    (S.partMap A (splitPar 𝓕 c z) ((𝓕.T.F c).𝒟.proj (S.partPar A (splitPar 𝓕 c z)) q)))

variable (S : VaryGluing (𝓕.T.F c) D τ₀) {A : Set (Y c).nodes} {p₀ : (𝓕.PSp N hB) 0}

/-- `partVal` depends on the point of the glued surface only. -/
theorem partVal_congr {i : Fin (B.top + 1)} {z : Λ × (𝓕.PSp N hB) 0} {q q' : (Y c).S} (h : (𝓕.T.F c).𝒟.proj (S.partPar A (splitPar 𝓕 c z)) q = (𝓕.T.F c).𝒟.proj (S.partPar A (splitPar 𝓕 c z)) q') :
    partVal L β S A i z q = partVal L β S A i z q' := by rw [partVal, h]; rfl

/-- On the part which is used, `partVal` is `splitVal`. -/
theorem partVal_eq (hA : ∀ x : nodalPts (Y c), nodeOf x ∈ A → ∀ w ∈ OΛ, ∀ z, (D.Γ x).G (w, z) = z) {i : Fin (B.top + 1)} {z : Λ × (𝓕.PSp N hB) 0} (hg : S.PartGood (splitPar 𝓕 c z)) {q : (Y c).S}
    (hq : q ∈ D.dom (𝓕.T.F c).𝒟 S.r (S.b (splitPar 𝓕 c z)) (z.1, S.v (splitPar 𝓕 c z))) : partVal L β S A i z q = splitVal L β S i z q := by
  rw [partVal, splitVal]
  exact congrArg _ (congrArg _ (hg.partMap_proj hA hq))

/-- **Near a point which is not nodal** `partVal` is `splitVal`. -/
theorem eventually_partVal_eq (hA : ∀ x : nodalPts (Y c), nodeOf x ∈ A → ∀ w ∈ OΛ, ∀ z, (D.Γ x).G (w, z) = z) (hp : p₀.1 ∈ glueOpen hB) (h0 : 𝓕.famPar p₀ c = 0) {q₀ : (Y c).S} (hq : ∀ x : nodalPts (Y c), q₀ ≠ x.1)
    (i : Fin (B.top + 1)) : ∀ᶠ y : (Λ × (𝓕.PSp N hB) 0) × (Y c).S in 𝓝 ((τ₀, p₀), q₀), partVal L β S A i y.1 y.2 = splitVal L β S i y.1 y.2 := by
  obtain ⟨r₀, hr, hr1, hr2⟩ := exists_small_radius (𝓕.T.F c).𝒟 hq
  obtain ⟨θ, t1, -, -⟩ := S.core r₀ hr hr1
  have near : ∀ᶠ q in 𝓝 q₀, ∀ x, q ∉ (𝓕.T.F c).𝒟.disk x r₀ := eventually_all.2 fun x =>
    Filter.mem_of_superset ((isClosed_cdisk x hr1).isOpen_compl.mem_nhds (hr2 x)) fun q hq h => hq (disk_subset_cdisk _ _ h)
  have cs := (continuousAt_splitPar (Λ := Λ) (c := c) (τ₀ := τ₀) hp).tendsto
  rw [show splitPar 𝓕 c (τ₀, p₀) = (τ₀, 0) from Prod.ext rfl h0] at cs
  filter_upwards [(continuous_fst.tendsto ((τ₀, p₀), q₀)).eventually (cs.eventually (t1.and S.eventually_partGood)), (continuous_snd.tendsto ((τ₀, p₀), q₀)).eventually near] with y a b
  exact partVal_eq S hA a.2 (a.1 _ b).2.1

/-- **The maps `partVal` are sc-smooth** near the points which are not nodal or punctures. -/
theorem surfScAt_partVal (hA : ∀ x : nodalPts (Y c), nodeOf x ∈ A → ∀ w ∈ OΛ, ∀ z, (D.Γ x).G (w, z) = z) (hβ : IsCutoff β) (hp : GlueReg p₀.1) (hO : ∀ c, 𝓕.famPar p₀ c ∈ (𝓕.T.F c).O) (h0 : 𝓕.famPar p₀ c = 0)
    {w : ℕ → ℝ} {w0 : 0 ≤ w 0} {wmono : StrictMono w} {q₀ : (Y c).S} (hn : (⟨c, q₀⟩ : (NodedSurface.sigma Y).S) ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts) {i : Fin (B.top + 1)} (hi : i = flo hB ⟨c, q₀⟩) :
    SurfScAt (A := E2) (E := Tgt N) (X := 𝓕.TSp Λ N hB) w w0 wmono (partVal L β S A i) (τ₀, p₀) q₀ := by
  have hnn : ∀ x : nodalPts (Y c), q₀ ≠ x.1 := fun x h => hn (Or.inr (mem_nodalPts_sigma.2 (show q₀ ∈ nodalPts (Y c) by rw [h]; exact x.2)))
  refine (surfScAt_splitVal (L := L) (w := w) (w0 := w0) (wmono := wmono) S (j := id) hβ hp hO h0 (Eventually.of_forall fun _ => contMDiffAt_id)
    (by have h7 := mfderiv_id (I := 𝓘(ℝ, E2)) (x := q₀); exact h7 ▸ injective_id) hn hi).congr ?_
  exact (eventually_partVal_eq (L := L) (β := β) S hA hp.mem h0 hnn i).mono fun _ h => h.symm

theorem scAt_partVal_disc (hA : ∀ x : nodalPts (Y c), nodeOf x ∈ A → ∀ w ∈ OΛ, ∀ z, (D.Γ x).G (w, z) = z) (hβ : IsCutoff β) (hp : GlueReg p₀.1) (hO : ∀ c, 𝓕.famPar p₀ c ∈ (𝓕.T.F c).O) (h0 : 𝓕.famPar p₀ c = 0)
    {w : ℕ → ℝ} {w0 : 0 ≤ w 0} {wmono : StrictMono w} (x : nodalPts (Y c)) {ζ : ℂ} (hζ : ζ ≠ 0) (hζ1 : ‖ζ‖ ≤ 1) {i : Fin (B.top + 1)} (hi : i = flo hB ⟨c, x.1⟩) :
    ScAt (X := 𝓕.TSp Λ N hB) w w0 wmono (fun z ζ => partVal L β S A i z ((𝓕.T.F c).𝒟.pt x ζ)) (τ₀, p₀) ζ := by
  have hd : 𝓕.𝔅.𝒟 c = (𝓕.T.F c).𝒟 := 𝓕.discs c
  obtain ⟨q, rfl⟩ := General.exists_expPolar hζ
  have hq : 0 ≤ q.1 := by
    rw [General.norm_expPolar', Real.exp_le_one_iff] at hζ1
    nlinarith [Real.pi_pos]
  refine scAt_symm (X := 𝓕.TSp Λ N hB) ((𝓕.T.F c).𝒟.hol x) (mem_target hζ1) (surfScAt_partVal S hA hβ hp hO h0 ?_ ?_)
  · rintro (h | h)
    · have h1 := pt_notMem_punct 𝓕.𝔅 x hq hB
      rw [hd] at h1
      exact h1 h
    · have h1 : (𝓕.T.F c).𝒟.pt x (expPolar q) ∈ nodalPts (Y c) := mem_nodalPts_sigma.1 h
      have h2 : x = ⟨_, h1⟩ := eq_of_mem (𝒟 := (𝓕.T.F c).𝒟) (pt_mem_cdisk hζ1 hζ1) (self_mem_cdisk ⟨_, h1⟩ zero_le_one)
      have h3 := congrArg ((𝓕.T.F c).𝒟.chart x) (congrArg Subtype.val h2)
      exact hζ ((chart_pt hζ1).symm.trans (h3.symm.trans ((𝓕.T.F c).𝒟.zero x)))
  · have h1 := flo_pt 𝓕.𝔅 x hζ1 hB
    rw [hd] at h1
    exact hi.trans h1.symm

/-- **The coordinates at a node inside a floor.** Let `x` be a node in `A`, not a puncture, and `a(p₀) = 0`. Near `(τ₀, p₀)` the map `partVal` on the two discs of the node is the element with the coordinates
`(b_x(y), v, h)`, `v` and `h` sc-smooth; for `b_x = 0` the value at the two nodal points is `v`. -/
theorem exists_partNode (hA : ∀ x : nodalPts (Y c), nodeOf x ∈ A → ∀ w ∈ OΛ, ∀ z, (D.Γ x).G (w, z) = z) (hβ : IsCutoff β) (hβ' : IsCutoff β') (hp : GlueReg p₀.1) (hO : ∀ c, 𝓕.famPar p₀ c ∈ (𝓕.T.F c).O) (h0 : 𝓕.famPar p₀ c = 0)
    (x : nodalPts (Y c)) (hx : nodeOf x ∈ A) (hxp : (⟨c, x.1⟩ : (NodedSurface.sigma Y).S) ∉ B.punct) :
    ∃ O : Set (Λ × (𝓕.PSp N hB) 0), IsOpen O ∧ (τ₀, p₀) ∈ O ∧ ∃ v : Λ × (𝓕.PSp N hB) 0 → (nvSc N (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _)) 0, IsScSmooth (E := 𝓕.TSp Λ N hB) O v ∧
      (∀ z ∈ O, ∀ q : ℝ × ℝ, 0 ≤ q.1 → (S.b (splitPar 𝓕 c z) (nodeOf x) ≠ 0 → q.1 < glLength (S.b (splitPar 𝓕 c z) (nodeOf x))) →
        partVal L β S A (flo hB ⟨c, x.1⟩) z ((𝓕.T.F c).𝒟.pt x (expPolar q)) = nodeLow β' (S.b (splitPar 𝓕 c z) (nodeOf x)) (v z).1 (v z).2 q ∧
        partVal L β S A (flo hB ⟨c, x.1⟩) z ((𝓕.T.F c).𝒟.pt (partner x) (expPolar q)) = nodeUp β' (S.b (splitPar 𝓕 c z) (nodeOf x)) (v z).1 (v z).2 q) ∧
      ∀ z ∈ O, S.b (splitPar 𝓕 c z) (nodeOf x) = 0 → partVal L β S A (flo hB ⟨c, x.1⟩) z x.1 = (v z).1 ∧ partVal L β S A (flo hB ⟨c, x.1⟩) z (partner x).1 = (v z).1 := by
  have hx' : nodeOf (partner x) ∈ A := by rwa [nodeOf_partner]
  have hn := mem_nodes_sigma.2 ⟨c, x, rfl, rfl⟩
  have hxp' := (notMem_punct_of_node hB hn hxp).1
  have hfx : flo hB ⟨c, (partner x).1⟩ = flo hB ⟨c, x.1⟩ := Fin.ext (notMem_punct_of_node hB hn hxp).2.symm
  have e0 : splitPar 𝓕 c (τ₀, p₀) = (τ₀, 0) := Prod.ext rfl h0
  have cs := continuousAt_splitPar (Λ := Λ) (c := c) (τ₀ := τ₀) hp.mem
  have cs' := cs.tendsto
  rw [e0] at cs'
  have hdense : ∀ᶠ y in 𝓝 (τ₀, (0 : (𝓕.T.F c).Param)), (S.partPar A y).at' x = 0 → ∃ᶠ s in 𝓝 y, (S.partPar A s).at' x ≠ 0 := by
    filter_upwards [(S.b_eq_zero_iff.and S.eventually_partGood).eventually_nhds] with y hy hy0
    have h2 := hy.self_of_nhds
    rw [h2.2.at_of_mem hx] at hy0
    have h3 : y.2.1 (nodeOf x) = 0 := (h2.1 _).1 (gluingConst_eq_zero_iff.1 hy0)
    let f : ℝ → Λ × (𝓕.T.F c).Param := fun t => (y.1, (y.2.1 + fun _ => (t : ℂ), y.2.2))
    have cf : Tendsto f (𝓝[≠] 0) (𝓝 y) := by
      have h4 : Continuous f := by
        refine continuous_const.prodMk ((continuous_const.add (continuous_pi fun _ => Complex.continuous_ofReal)).prodMk continuous_const)
      have h5 := (h4.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      have h6 : f 0 = y := Prod.ext rfl (Prod.ext (funext fun e => by simp [f]) rfl)
      rwa [h6] at h5
    refine cf.frequently (Eventually.frequently ?_)
    filter_upwards [cf.eventually hy, self_mem_nhdsWithin] with t ht ht0
    rw [ht.2.at_of_mem hx]
    refine fun h7 => ht0 ?_
    have h8 := (ht.1 _).1 (gluingConst_eq_zero_iff.1 h7)
    have h9 : y.2.1 (nodeOf x) + (t : ℂ) = 0 := h8
    rw [h3, zero_add] at h9
    exact Complex.ofReal_eq_zero.1 h9
  have hcont : ∀ᶠ y in 𝓝 (τ₀, (0 : (𝓕.T.F c).Param)), ContinuousAt (fun s => (S.partPar A s).at' x) y := by
    filter_upwards [S.smooth, S.eventually_partGood.eventually_nhds] with y h1 h2
    have h3 : ContinuousAt (fun s => gluingConst (S.b s (nodeOf x))) y := contDiff_gluingConst.continuous.continuousAt.comp ((continuous_apply (nodeOf x)).continuousAt.comp (continuousAt_fst.comp h1.continuousAt))
    exact h3.congr (h2.mono fun s hs => (hs.at_of_mem hx).symm)
  have ev := eventually_splitVal (L := L) (β := β) S hβ hp hO h0
  obtain ⟨O, hOs, hOo, hO₀⟩ := _root_.mem_nhds_iff.1 ((ev.mono fun z h => (⟨h.1, h.2.1, h.2.2.1⟩ : GlueReg z.2.1 ∧ (∀ c, 𝓕.famPar z.2 c ∈ (𝓕.T.F c).O) ∧ S.o (splitPar 𝓕 c z) = 𝓕.parO z.2 c)).and
    ((cs'.eventually (S.o_val.and (S.eventually_partGood.and (S.node.and S.b_eq_zero_iff))))))
  have hd := isScDomain_open (X := 𝓕.TSp Λ N hB) hOo
  -- the data
  have hp1 : IsScSmooth (E := 𝓕.TSp Λ N hB) (F := GSp δ hB N) O fun z => z.2.1 :=
    IsScSmooth.comp hd (isScDomain_univ _) ((ScBanach.fstOp (GSp δ hB N) (ScBanach.const 𝓕.DefPar)).isScSmooth (isScDomain_univ _)) ((ScBanach.prodSndOp (ScBanach.const Λ) (𝓕.PSp N hB)).isScSmooth hd) (mapsTo_univ _ _)
  have hpv := IsScSmooth.comp hd (isScDomain_univ _) (isScSmooth_gV (δ := δ) (hB := hB) (N := N)) hp1 (mapsTo_univ _ _)
  let a : Λ × (𝓕.PSp N hB) 0 → ℂ := fun z => (𝓕.famPar z.2 c).1 (nodeOf x)
  have hθ := isScSmooth_splitPar (Λ := Λ) (𝓕 := 𝓕) (c := c) hOo fun z hz => (hOs hz).1.1
  have haS : IsScSmooth (E := 𝓕.TSp Λ N hB) (F := ScBanach.const ℂ) O a :=
    isScSmooth_contDiff_comp hd hθ (g := fun y : Λ × (𝓕.T.F c).Param => y.2.1 (nodeOf x)) ((contDiff_apply ℝ ℂ (nodeOf x)).comp (contDiff_fst.comp contDiff_snd))
  have ha : ∀ z, a z = glPar z.2.1 s((⟨c, x.1⟩ : (NodedSurface.sigma Y).S), ⟨c, (partner x).1⟩) := fun z => by
    have h5 : a z = glPar z.2.1 (Sym2.map (Sigma.mk c) (nodeOf x).1) := rfl
    rw [h5, nodeOf_eq]; rfl
  have ha0 : a (τ₀, p₀) = 0 := by change (𝓕.famPar p₀ c).1 (nodeOf x) = 0; rw [h0]; rfl
  let b : Λ × (𝓕.PSp N hB) 0 → Tgt N := fun z => mapOf δ 𝓕.𝔅 L hB z.2.1.2.2 ⟨c, x.1⟩
  let h : Λ × (𝓕.PSp N hB) 0 → (orbitSc N (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _)) 0 := fun z => nodeH 𝓕.𝔅 L hB hn hxp z.2.1.2.2
  have hbS : IsScSmooth (E := 𝓕.TSp Λ N hB) (F := ScBanach.const (Tgt N)) O b := IsScSmooth.comp hd (isScDomain_univ _) (isScSmooth_mapOf 𝓕.𝔅 L hB hxp) hpv (mapsTo_univ _ _)
  have hhS : IsScSmooth (E := 𝓕.TSp Λ N hB) O h := IsScSmooth.comp hd (isScDomain_univ _) (isScSmooth_nodeH 𝓕.𝔅 L hB hn hxp) hpv (mapsTo_univ _ _)
  have hfam : NeckFamily (X := 𝓕.TSp Λ N hB) (splitPar 𝓕 c) a univ O (τ₀, p₀) (𝓕.T.F c).𝒟 (𝓕.T.F c).𝒟 x x (id : Λ × (𝓕.T.F c).Param → _) (S.partPar A) (fun y => (𝓕.T.F c).c .exponential (S.o y)) (S.partMap A) (splitPar 𝓕 c) := {
    neck := by rw [e0]; exact S.neckFactorAt hA x hx
    neck_partner := by rw [e0]; exact S.neckFactorAt hA (partner x) hx'
    cont := Eventually.of_forall fun _ => continuousAt_id
    cont' := by rw [e0]; exact hcont
    dense := by rw [e0]; exact hdense
    cont_τ := cs
    eq_θ := fun _ _ => rfl
    par := fun z hz _ => congrArg (fun o : (𝓕.T.F c).Param => gluingConst (o.1 (nodeOf x))) (hOs hz).2.1 }
  obtain ⟨d, e1, e2, e3, e4, e5, hds, T₁, O₁, hO₁, hp₁, hs₁, key⟩ := hfam.exists_nodeData hOo hO₀ haS hbS hhS hθ (isScSmooth_const_val hd (0 : ℝ)) ha0 β
  have hd₁ := isScDomain_open (X := 𝓕.TSp Λ N hB) hO₁
  have hds₁ : d.SmoothAt O₁ (τ₀, p₀) := ⟨hO₁, hp₁, IsScSmooth.of_subset hd₁ hs₁ hds.a, IsScSmooth.of_subset hd₁ hs₁ hds.b, IsScSmooth.of_subset hd₁ hs₁ hds.h,
    IsScSmooth.of_subset hd₁ hs₁ hds.θ, IsScSmooth.of_subset hd₁ hs₁ hds.σ, hds.Ax, hds.Ay, hds.U, hds.U_zero, hds.a_zero⟩
  have hap : ∀ z ∈ O₁, d.a' z = S.b (splitPar 𝓕 c z) (nodeOf x) := fun z hz => gluingConst_inj ((key z hz).1.symm.trans ((hOs (hs₁ hz)).2.2.1.at_of_mem hx))
  set T₀ : ℝ := max T₁ 0
  have hnew : ∀ z ∈ O₁, d.IsNewMap β T₀ z (fun q => partVal L β S A (flo hB ⟨c, x.1⟩) z ((𝓕.T.F c).𝒟.pt x (expPolar q))) fun q => partVal L β S A (flo hB ⟨c, x.1⟩) z ((𝓕.T.F c).𝒟.pt (partner x) (expPolar q)) := fun z hz => by
    obtain ⟨⟨g1, g2, g3⟩, -⟩ := hOs (hs₁ hz)
    have hr : IsNodeRead (𝒟 := (𝓕.T.F c).𝒟) (c := (𝓕.T.F c).c .exponential (S.o (splitPar 𝓕 c z))) β x (glPar z.2.1 s((⟨c, x.1⟩ : (NodedSurface.sigma Y).S), ⟨c, (partner x).1⟩))
        (tShift (gluedShift z.2.1.1 (flo hB ⟨c, x.1⟩)) (mapOf δ 𝓕.𝔅 L hB z.2.1.2.2 ⟨c, x.1⟩)) (nodeH 𝓕.𝔅 L hB hn hxp z.2.1.2.2)
        (vecGlue (𝓕.T.F c).𝒟 ((𝓕.T.F c).c .exponential (S.o (splitPar 𝓕 c z))) β (fun y => shiftedMap 𝓕.𝔅 L z.2.1 ⟨c, y⟩)) := by
      rw [g3]; exact isNodeRead_gval (L := L) hβ g1 g2 x hxp
    have hk := (key z hz).2 (fun ζ => tShift (-gluedShift z.2.1.1 (flo hB ⟨c, x.1⟩)) (vecGlue (𝓕.T.F c).𝒟 ((𝓕.T.F c).c .exponential (S.o (splitPar 𝓕 c z))) β (fun y => shiftedMap 𝓕.𝔅 L z.2.1 ⟨c, y⟩) ζ)) fun q hq hq' => by
      rw [e1, ha z] at hq'
      obtain ⟨r1, r2⟩ := hr q hq hq'
      rw [e1, e2, e3, ha z]
      refine ⟨(congrArg (tShift _) r1).trans ?_, (congrArg (tShift _) r2).trans ?_⟩
      · rw [nodeLow_tShift hβ, tShift_tShift, neg_add_cancel, tShift_zero]
      · rw [nodeUp_tShift hβ, tShift_tShift, neg_add_cancel, tShift_zero]
    refine (hk.mono (le_max_left _ _)).congr (le_max_right _ _) (fun q _ => ?_) fun q _ => ?_
    · simp only [neg_zero, tShift_zero]; rfl
    · simp only [neg_zero, tShift_zero]; rfl
  obtain ⟨O₂, hO₂, hp₂, hs₂, -, hb', -, h', hh', hv⟩ := exists_nodeTransition d hβ hβ' (δ.wt_lt none) hds₁ (vx := fun z ζ => partVal L β S A (flo hB ⟨c, x.1⟩) z ((𝓕.T.F c).𝒟.pt x ζ))
    (vy := fun z ζ => partVal L β S A (flo hB ⟨c, x.1⟩) z ((𝓕.T.F c).𝒟.pt (partner x) ζ)) T₀ hnew
    (fun ζ hζ hζ1 => scAt_partVal_disc S hA hβ hp hO h0 x hζ hζ1 rfl) fun ζ hζ hζ1 => scAt_partVal_disc S hA hβ hp hO h0 (partner x) hζ hζ1 hfx.symm
  have hd₂ := isScDomain_open (X := 𝓕.TSp Λ N hB) hO₂
  refine ⟨O₂, hO₂, hp₂, fun z => (d.b' z, h' z), hb'.scPair hd₂ hh', fun z hz q hq hq' => ?_, fun z hz hb0 => ?_⟩
  · have h5 := hv z hz q hq
    rw [hap z (hs₂ hz)] at h5
    exact h5 hq'
  · obtain ⟨⟨g1, g2, g3⟩, g4, g5, g6, g7⟩ := hOs (hs₁ (hs₂ hz))
    have h1 : (splitPar 𝓕 c z).2.1 (nodeOf x) = 0 := (g7 _).1 hb0
    have hb1 : d.b' z = mapOf δ 𝓕.𝔅 L hB z.2.1.2.2 ⟨c, x.1⟩ := by rw [NodeData.b', e2, e5, neg_zero, tShift_zero]
    have val : ∀ y : nodalPts (Y c), nodeOf y = nodeOf x → (⟨c, y.1⟩ : (NodedSurface.sigma Y).S) ∉ B.punct → flo hB ⟨c, y.1⟩ = flo hB ⟨c, x.1⟩ →
        partVal L β S A (flo hB ⟨c, x.1⟩) z y.1 = mapOf δ 𝓕.𝔅 L hB z.2.1.2.2 ⟨c, y.1⟩ := fun y hy hyp hyf => by
      obtain ⟨n1, n2⟩ := g6 y ((congrArg (splitPar 𝓕 c z).2.1 hy).trans h1)
      rw [partVal_eq S hA g5 n1, splitVal, n2]
      refine (congrArg _ ((vecGlue_core hβ fun y' h3 h4 => h3 ?_).trans (shiftedMap_apply 𝓕.𝔅 L z.2.1 hyp))).trans ?_
      · rw [eq_of_mem (disk_subset_cdisk _ _ h4) (self_mem_cdisk y zero_le_one)]
        exact (congrArg (fun o : (𝓕.T.F c).Param => gluingConst (o.1 (nodeOf y))) g4).trans ((congrArg gluingConst ((congrArg (splitPar 𝓕 c z).2.1 hy).trans h1)).trans gluingConst_zero)
      · rw [hyf, tShift_tShift, neg_add_cancel, tShift_zero]
    refine ⟨(val x rfl hxp rfl).trans hb1.symm, (val (partner x) (nodeOf_partner x) hxp' hfx).trans ?_⟩
    exact (mapOf_node 𝓕.𝔅 L hn hxp z.2.1.2.2).trans hb1.symm

end SFT
