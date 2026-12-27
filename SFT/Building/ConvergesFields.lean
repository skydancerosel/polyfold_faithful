import SFT.Building.ConvergesIso
import SFT.Building.GoodData
import SFT.Building.PiecesNearChain

/-!
# The domains, the data and the core in the criterion for convergence

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, Geom. Topol. 7 (2003), 7.3 and Theorem 10.1; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*
(arXiv 1808.07147), Theorem 11.3 and Section 13.1.

For `J̃`-holomorphic buildings `B_n` with maps which converge as in `GeometricLim`, **`DomRep.exists_fields`** gives those parts of `FamConv` which concern the domains, the data and the maps off the discs: the parameters
of the nodal pairs, the isomorphisms with the glued data, and the convergence of the core. The parameters `P_n` of the maps at the interfaces and punctures are variables; what is required of them is that they
converge, that the necks have the lengths and twists `(R_n, ϑ_n)` which belong to `(r_n, P_n)`, and that they give the angles at the interfaces which are not glued. The necks and the half-cylinders at the punctures are
the subject of the fields `iface`, `node` and `free`, which are not treated here.

* `exists_nodePar`: the parameters of the nodal pairs inside the floors, which tend to `0`.
* `BuildingDisks.mem_angleOf_iff`: the angles of a map, by the coordinates of the discs.
* `mem_dom_of_notMem_deep`: the points off the parts `{s ≥ 2}` of the discs lie in the glued surfaces.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open GWMemoir.Neck

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {I : Type} [Fintype I] {X : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma X)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ} {P F₀ : Set (NodedSurface.sigma X).S}

/-! ## 1. Parameters, angles, and the points off the discs -/

/-- **The parameters of the nodal pairs inside the floors.** -/
theorem exists_nodePar {ι : Type} {l : Filter ι} {cc : ι → MultiPar X} (h : ∀ c x, Tendsto (fun i => (cc i c).at' x) l (𝓝 0)) :
    ∃ a : ι → FloorNode B → ℂ, Tendsto a l (𝓝 0) ∧ ∀ᶠ i in l, ∀ e : FloorNode B, ∀ z ∈ e.1, gluingConst (a i e) = (cc i).at' z := by
  classical
  have hrep : ∀ e : FloorNode B, ∃ (c : I) (x : General.nodalPts (X c)), e.1 = s(inc X c x.1, inc X c (partner x).1) := fun e => by
    obtain ⟨z, z', h⟩ : ∃ z z', e.1 = s(z, z') := by
      obtain ⟨p, hp⟩ := e
      induction p using Sym2.inductionOn with
      | _ z z' => exact ⟨z, z', rfl⟩
    have h1 := e.2.1
    rw [h] at h1
    obtain ⟨c, x, rfl, rfl⟩ := mem_nodes_sigma.1 h1
    exact ⟨c, x, h⟩
  choose c x hx using hrep
  let f : ι → FloorNode B → ℂ := fun i e => (cc i (c e)).at' (x e)
  let a : ι → FloorNode B → ℂ := fun i e => if h : ∃ a, gluingConst a = f i e then h.choose else 0
  have key : ∀ e, ∀ ε > 0, ∀ᶠ i in l, gluingConst (a i e) = f i e ∧ ‖a i e‖ < ε := fun e ε hε => by
    have h0 : 0 < ‖gluingConst ε‖ := norm_pos_iff.2 fun h => (by exact_mod_cast hε.ne' : (ε : ℂ) ≠ 0) (gluingConst_eq_zero_iff.1 h)
    have h1 : ∀ᶠ i in l, ‖f i e‖ < ‖gluingConst ε‖ := ((h (c e) (x e)).norm.congr fun _ => rfl).eventually (gt_mem_nhds (by rwa [norm_zero]))
    filter_upwards [h1] with i hi
    obtain ⟨b, hb, hb'⟩ := exists_gluingConst_eq hε hi
    have h2 : ∃ a, gluingConst a = f i e := ⟨b, hb⟩
    have h3 : gluingConst (a i e) = f i e := by rw [show a i e = h2.choose from dif_pos h2]; exact h2.choose_spec
    exact ⟨h3, by rwa [gluingConst_inj (h3.trans hb.symm)]⟩
  refine ⟨a, tendsto_pi_nhds.2 fun e => Metric.tendsto_nhds.2 fun ε hε => (key e ε hε).mono fun i hi => (dist_zero_right _).trans_lt hi.2, ?_⟩
  refine eventually_all.2 fun e => (key e 1 one_pos).mono fun i hi z hz => hi.1.trans ?_
  have h1 : (cc i).at' (inc X (c e) (x e).1) = f i e := (cc i).at_mk (x e)
  rw [hx e, Sym2.mem_iff] at hz
  rcases hz with rfl | rfl
  · exact h1.symm
  · have h2 := e.2.1
    rw [hx e] at h2
    exact h1.symm.trans ((cc i).at_eq_of_mem_nodes h2)

/-- At an interface pair the coordinates are the ones of the discs at the nodal points. -/
theorem chart_iface (hB : B.IsShape) (𝔅 : BuildingDisks B) {c : I} (x : General.nodalPts (X c)) : 𝔅.chart ⟨c, x.1⟩ = sigmaChart c ((𝔅.𝒟 c).chart x) :=
  chart_nodal' x fun h => Set.disjoint_left.1 hB.free_nodal (h.elim (fun h => Or.inl (Or.inl h)) Or.inr) (mem_nodalPts_sigma.2 x.2)

/-- **The angles of a map**, by the coordinates of the discs. -/
theorem BuildingDisks.mem_angleOf_iff (𝔅 : BuildingDisks B) (v : (ZSp δ hB N) 0) {c : I} (x : General.nodalPts (X c)) (h : B.IsIface (inc X c x.1) (inc X c (partner x).1)) (w : E2 × E2) :
    w ∈ angleOf δ 𝔅 hB v (inc X c x.1) (inc X c (partner x).1) ↔ ∃ r : ℝ, 0 < r ∧ dProd ((𝔅.𝒟 c).chart x) ((𝔅.𝒟 c).chart (partner x)) x.1 (partner x).1 w =
      r * Complex.exp (-2 * Real.pi * ((ZSp.par v).1 ⟨(inc X c x.1, inc X c (partner x).1), h⟩).2.2.2 * Complex.I) := by
  have e : ∀ (y : General.nodalPts (X c)) (v : E2), (show ℂ from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (𝔅.chart (inc X c y.1)) (inc X c y.1) v) = (X c).areaMD ((𝔅.𝒟 c).chart y) y.1 v := fun y v => by
    have h1 : ∀ p : (X c).S, 𝔅.chart (inc X c y.1) ⟨c, p⟩ = (𝔅.𝒟 c).chart y p := fun p => by
      rw [show 𝔅.chart (inc X c y.1) = _ from chart_iface hB.isShape 𝔅 y]; exact sigmaChart_apply c _ p
    exact congrArg (fun T : E2 →L[ℝ] ℂ => T v) (mfderiv_piece c h1 y.1)
  rw [mem_angleOf]
  constructor
  · rintro ⟨h', r, hr, h1⟩
    exact ⟨r, hr, (congrArg₂ (· * ·) (e x w.1) (e (partner x) w.2)).symm.trans h1⟩
  · rintro ⟨r, hr, h1⟩
    exact ⟨h, r, hr, (congrArg₂ (· * ·) (e x w.1) (e (partner x) w.2)).trans h1⟩

/-- **The points off the discs `{s ≥ 2}`** lie in the glued surfaces, if the parameters are small. -/
theorem mem_dom_of_notMem_deep (𝔅 : BuildingDisks B) {m : MultiPar X} (h : ∀ c x, ‖(m c).at' x‖ ≤ Real.exp (-2 * Real.pi * 2)) {y : (NodedSurface.sigma X).S} (hy : y ∉ deep 𝔅 hB 2) :
    y ∈ MultiDisks.dom 𝔅.𝒟 m := by
  obtain ⟨c, q⟩ := y
  intro x _ hq
  refine hy (mem_iUnion₂.2 ⟨inc X c x.1, (endSystem δ hB).finite_pts.mem_toFinset.2 ((mem_pts_iff hB).2 (Or.inr (mem_nodalPts_sigma.2 x.2))), (𝔅.𝒟 c).chart x q, mem_closedBall_zero_iff.2 (hq.2.trans (h c x)), ?_⟩)
  rw [show 𝔅.chart (inc X c x.1) = _ from chart_iface hB.isShape 𝔅 x, sigmaChart_symm, ((𝔅.𝒟 c).chart x).left_inv hq.1]

/-! ## 2. The fields -/

variable {𝒰 : Ultrafilter ℕ} {𝒟 : ∀ c, SmallDiskStructure (X c)} {Z : ℕ → I → NodalSurface 0}
  {Φ : ∀ c, Degeneration 𝒰 (𝒟 c) fun n => Z n c} {Bn : ∀ n, BuildingData H (NodedSurface.sigma (Z n))}
  {Λ : GeometricLim Φ B Bn} {𝓕 : BuildingFamily B P F₀} (R : DomRep Λ 𝓕)

namespace DomRep

/-- The parameters of the glued surfaces are the `c_n`. -/
theorem gluePar_eq_cc {i : ℕ} {p : (𝓕.PSp N hB) 0} (hp : p.1 ∈ glueDom hB) (h1 : ∀ e : FloorNode B, ∀ z ∈ e.1, gluingConst (p.1.2.1 e) = (R.cc i).at' z)
    (h2 : ∀ c x (h : B.IsIface (inc X c x.1) (inc X c (partner x).1)), (R.cc i c).at' x = gluingConst (parGl (perOf B (inc X c x.1)) (p.1.1 (ifaceIdx hB ⟨(_, _), h⟩), ifPar hB ⟨(_, _), h⟩ p.1.2.2))) :
    gluePar p.1 = R.cc i := funext fun c => Subtype.ext (funext fun e => by
  obtain ⟨x, rfl⟩ := exists_nodeOf e
  change (gluePar p.1 c).at' x = (R.cc i c).at' x
  rw [gluePar_at hp]
  have key : ∀ y : General.nodalPts (X c), B.IsIface (inc X c y.1) (inc X c (partner y).1) → gluingConst (glPar p.1 s(inc X c y.1, inc X c (partner y).1)) = (R.cc i c).at' y := fun y h => by
    rw [h2 c y h]
    exact congrArg gluingConst (glPar_iface p.1 ⟨(_, _), h⟩)
  have hn : s(inc X c x.1, inc X c (partner x).1) ∈ (NodedSurface.sigma X).nodes := mem_nodes_sigma.2 ⟨c, x, rfl, rfl⟩
  rcases hB.isShape.floor_node _ _ hn with h | h | h
  · have h3 : B.IsNode (inc X c x.1) (inc X c (partner x).1) := ⟨hn, h⟩
    have h4 : ∀ y ∈ s(inc X c x.1, inc X c (partner x).1), y ∉ B.punct := fun y hy => by
      rcases Sym2.mem_iff.1 hy with rfl | rfl
      · exact hB.isShape.notMem_punct_of_isNode h3
      · exact hB.isShape.notMem_punct_of_isNode (x := inc X c (partner x).1) (y := inc X c x.1) ⟨by rw [Sym2.eq_swap]; exact hn, h.symm⟩
    exact (congrArg gluingConst (glPar_node p.1 ⟨_, hn, h4⟩)).trans ((h1 ⟨_, hn, h4⟩ _ (Sym2.mem_mk_left _ _)).trans ((R.cc i).at_mk x))
  · exact key x h
  · have h3 : B.IsIface (inc X c (partner x).1) (inc X c (partner (partner x)).1) := by rw [partner_partner]; exact h
    have h4 := key (partner x) h3
    rw [partner_partner, (R.cc i c).at_partner] at h4
    rw [← h4]
    exact congrArg (fun s => gluingConst (glPar p.1 s)) Sym2.eq_swap)

/-- **The domains, the data and the core.** Let the `B_n` be `J̃`-holomorphic buildings which converge to `B`. There are directions `d_n → d₀` at the interfaces, with `c_n = |c_n| d_n` and `d₀` the direction of the
angle of `B`, such that for all parameters `P_n` of the maps with

* `P_n → P(v₀)`,
* `c_n = e^{-2π(R + iϑ)}`, with the length and the twist which belong to `(r_n, P_n)`, at every interface,
* `e^{-2πiϑ_n} = d_n` at the interfaces with `c_n = 0`,

the `B_n` are isomorphic to the glued data with parameters `(r_n, a_n, P_n, v_n)`, `a_n → 0`; the map, read on `S`, is the one of `B_n` with the shifts `s_j(n)`; and on the core it agrees with elements of the space of maps which
converge to the map of `B`. -/
theorem exists_fields (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (A : AngleLim Φ B Bn) (hBn : ∀ n, (Bn n).IsBuilding 3 (δ.δ 0).δ)
    (hh₀ : ∀ x ∉ B.punct, x ∉ (NodedSurface.sigma X).nodalPts → ∀ v, (NodedSurface.sigma X).tmap B.a B.u x ((NodedSurface.sigma X).j.J x v) = J.Jtilde (B.u x) ((NodedSurface.sigma X).tmap B.a B.u x v))
    (hh : ∀ n, ∀ x ∉ (Bn n).punct, x ∉ (NodedSurface.sigma (Z n)).nodalPts → ∀ v, (NodedSurface.sigma (Z n)).tmap (Bn n).a (Bn n).u x ((NodedSurface.sigma (Z n)).j.J x v) =
      J.Jtilde ((Bn n).u x) ((NodedSurface.sigma (Z n)).tmap (Bn n).a (Bn n).u x v)) (L : BaseLoops B N) {v₀ : (ZSp δ hB N) 0} (hv : IsCenter 𝓕.𝔅 L v₀) :
    ∃ (d : ∀ c, General.nodalPts (X c) → ℕ → ℂ) (d₀ : ∀ c, General.nodalPts (X c) → ℂ),
      (∀ c x, B.IsIface (inc X c x.1) (inc X c (partner x).1) → ‖d₀ c x‖ = 1 ∧ (∀ᶠ i in 𝒰, ‖d c x i‖ = 1) ∧ Tendsto (d c x) 𝒰 (𝓝 (d₀ c x)) ∧ (∀ᶠ i in 𝒰, (R.cc i c).at' x = ‖(R.cc i c).at' x‖ * d c x i) ∧
        ∀ w, w ∈ B.angle (inc X c x.1) (inc X c (partner x).1) ↔ ∃ r : ℝ, 0 < r ∧ dProd ((𝓕.𝔅.𝒟 c).chart x) ((𝓕.𝔅.𝒟 c).chart (partner x)) x.1 (partner x).1 w = r * d₀ c x) ∧
      ∀ Pn : ℕ → NPar B, Tendsto Pn 𝒰 (𝓝 (ZSp.par v₀)) →
        (∀ᶠ i in 𝒰, ∀ c x (h : B.IsIface (inc X c x.1) (inc X c (partner x).1)),
          (R.cc i c).at' x = gluingConst (parGl (perOf B (inc X c x.1)) (Λ.par i (ifaceIdx hB ⟨(_, _), h⟩), (Pn i).1 ⟨(_, _), h⟩)) ∧
          ((R.cc i c).at' x = 0 → Complex.exp (-2 * Real.pi * ((Pn i).1 ⟨(_, _), h⟩).2.2.2 * Complex.I) = d c x i)) →
        ∃ (a : ℕ → FloorNode B → ℂ)
          (a' : ∀ i, (MultiDisks.glued 𝓕.𝔅.𝒟 (gluePar (𝓕.parPt (N := N) (hB := hB) (Λ.par i) (a i) (Pn i) (R.v i)).1) (𝓕.agrees_parO (𝓕.parPt (Λ.par i) (a i) (Pn i) (R.v i)))).S → ℝ)
          (u' : ∀ i, (MultiDisks.glued 𝓕.𝔅.𝒟 (gluePar (𝓕.parPt (N := N) (hB := hB) (Λ.par i) (a i) (Pn i) (R.v i)).1) (𝓕.agrees_parO (𝓕.parPt (Λ.par i) (a i) (Pn i) (R.v i)))).S → Q)
          (core : ℕ → ((endSystem δ hB).sp (Tgt N) 3 (by norm_num)) 0) (core₀ : ((endSystem δ hB).sp (Tgt N) 3 (by norm_num)) 0),
          Tendsto a 𝒰 (𝓝 0) ∧
          (∀ᶠ i in 𝒰, ∃ hb : (𝓕.gluedData _ (a' i) (u' i)).IsBuilding 3 (δ.δ 0).δ, Nonempty (Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) ⟨_, Bn i, hBn i⟩)) ∧
          (∀ᶠ i in 𝒰, gluePar (𝓕.parPt (N := N) (hB := hB) (Λ.par i) (a i) (Pn i) (R.v i)).1 = R.cc i ∧
            ∀ y ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (R.cc i), 𝓕.readMap (δ := δ) (hB := hB) L (𝓕.parPt (Λ.par i) (a i) (Pn i) (R.v i)) (a' i) (u' i) y = R.readS L.emb i y) ∧
          Tendsto core 𝒰 (𝓝 core₀) ∧
          (∀ᶠ i in 𝒰, ∀ y ∉ deep 𝓕.𝔅 hB 2, (endSystem δ hB).ev (Tgt N) (by norm_num) 0 y (core i) = 𝓕.readMap (δ := δ) (hB := hB) L (𝓕.parPt (Λ.par i) (a i) (Pn i) (R.v i)) (a' i) (u' i) y) ∧
          ∀ y ∉ deep 𝓕.𝔅 hB 2, (endSystem δ hB).ev (Tgt N) (by norm_num) 0 y core₀ = mapOf δ 𝓕.𝔅 L hB v₀ y := by
  classical
  obtain ⟨d, d₀, hd, hiso⟩ := R.exists_glueIso A hB.isShape hBn le_rfl (δ.δ 0).pos
  refine ⟨d, d₀, hd, fun Pn hPn hc => ?_⟩
  obtain ⟨a, ha, ha'⟩ := exists_nodePar (B := B) (cc := R.cc) fun c x => R.at_lim c x
  let p : ℕ → (𝓕.PSp N hB) 0 := fun i => 𝓕.parPt (Λ.par i) (a i) (Pn i) (R.v i)
  let v₁ : (ZSp δ hB N) 0 := ZSp.mk (ZSp.par v₀) 0
  have hp : Tendsto p 𝒰 (𝓝 (𝓕.pZero N hB v₁)) :=
    (Λ.tendsto_par.prodMk_nhds (ha.prodMk_nhds (hPn.prodMk_nhds tendsto_const_nhds))).prodMk_nhds R.v_lim
  have hg : ∀ᶠ i in 𝒰, (p i).1 ∈ glueOpen hB := hp.eventually (((isOpen_glueOpen hB).preimage continuous_fst).mem_nhds (mem_glueDom_of_zero rfl rfl).1)
  have hO : ∀ᶠ i in 𝒰, ∀ c, 𝓕.famPar (p i) c ∈ (𝓕.T.F c).O := eventually_all.2 fun c =>
    ((𝓕.tendsto_famPar v₁ c).comp hp).eventually ((𝓕.T.F c).isOpen_O.mem_nhds (𝓕.T.F c).zero_mem)
  have key : ∀ᶠ i in 𝒰, gluePar (p i).1 = R.cc i ∧ ∃ (a' : (MultiDisks.glued 𝓕.𝔅.𝒟 (gluePar (p i).1) (𝓕.agrees_parO (p i))).S → ℝ) (u' : (MultiDisks.glued 𝓕.𝔅.𝒟 (gluePar (p i).1) (𝓕.agrees_parO (p i))).S → Q),
      (∃ hb : (𝓕.gluedData (p i) a' u').IsBuilding 3 (δ.δ 0).δ, Nonempty (Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) ⟨_, Bn i, hBn i⟩)) ∧
      ∀ y ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar (p i).1), a' (𝓕.prP (p i) y) = (Bn i).a (inc (Z i) y.1 (R.pt i y.1 y.2)) - Λ.s (B.floor y) i + gluedShift (Λ.par i) (flo hB y) ∧
        u' (𝓕.prP (p i) y) = (Bn i).u (inc (Z i) y.1 (R.pt i y.1 y.2)) := by
    filter_upwards [hg, hO, ha', hc, Λ.eventually_par, hiso] with i h1 h2 h3 h4 h5 h6
    have hx : (p i).1 ∈ glueDom hB := ⟨h1, fun m => (h5 m).1⟩
    have e1 : gluePar (p i).1 = R.cc i := R.gluePar_eq_cc hx h3 fun c x h => (h4 c x h).1
    have e2 : (fun c => (𝓕.S.G c).𝔡.j (𝓕.parO (p i) c).1.2) = fun c => (𝓕.S.G c).𝔡.j (R.v i c) := funext fun c => by
      rw [show (𝓕.parO (p i) c).1 = 𝓕.famPar (p i) c from optO_val _ (h2 c)]; rfl
    refine ⟨e1, h6 _ _ (𝓕.agrees_parO (p i)) e1 e2 (Λ.par i) (angleOf δ 𝓕.𝔅 hB (p i).1.2.2) (isShape_withAngles 𝓕.𝔅 _) (admissible_withAngles hx) (fun m => (h5 m).2.1) (fun m => (h5 m).2.2) ?_⟩
    intro c x h h0 w
    rw [e1] at h0
    rw [𝓕.𝔅.mem_angleOf_iff _ x h, ← (h4 c x h).2 h0]
    rfl
  have hne : Nonempty Q := by
    obtain ⟨y, -⟩ := hB.isShape.floor_surj 0 (Nat.zero_le _)
    exact ⟨B.u y⟩
  let Pr : ∀ i, ((MultiDisks.glued 𝓕.𝔅.𝒟 (gluePar (p i).1) (𝓕.agrees_parO (p i))).S → ℝ) → ((MultiDisks.glued 𝓕.𝔅.𝒟 (gluePar (p i).1) (𝓕.agrees_parO (p i))).S → Q) → Prop := fun i a' u' =>
      (∃ hb : (𝓕.gluedData (p i) a' u').IsBuilding 3 (δ.δ 0).δ, Nonempty (Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) ⟨_, Bn i, hBn i⟩)) ∧
      ∀ y ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar (p i).1), a' (𝓕.prP (p i) y) = (Bn i).a (inc (Z i) y.1 (R.pt i y.1 y.2)) - Λ.s (B.floor y) i + gluedShift (Λ.par i) (flo hB y) ∧
        u' (𝓕.prP (p i) y) = (Bn i).u (inc (Z i) y.1 (R.pt i y.1 y.2))
  have key' : ∀ i, ∃ a' u', (∃ a' u', Pr i a' u') → Pr i a' u' := fun i => by
    by_cases h : ∃ a' u', Pr i a' u'
    · obtain ⟨a', u', h⟩ := h
      exact ⟨a', u', fun _ => h⟩
    · exact ⟨fun _ => 0, fun _ => hne.some, fun h' => absurd h' h⟩
  choose a' u' hau using key'
  obtain ⟨core, core₀, h1, h2, h3⟩ := R.exists_core (J := J) h𝒰 hB hBn hh₀ hh L.smooth (by norm_num : 2 ≤ 3)
  have hread : ∀ᶠ i in 𝒰, gluePar (p i).1 = R.cc i ∧ ∀ y ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (R.cc i), 𝓕.readMap (δ := δ) (hB := hB) L (p i) (a' i) (u' i) y = R.readS L.emb i y := by
    filter_upwards [key] with i ⟨h4, h5⟩
    refine ⟨h4, fun y hy => ?_⟩
    obtain ⟨h6, h7⟩ := (hau i h5).2 y (h4.symm ▸ hy)
    exact Prod.ext ((congrArg (· - gluedShift (Λ.par i) (flo hB y)) h6).trans (add_sub_cancel_right _ _)) (congrArg L.emb h7)
  have hsmall : ∀ᶠ i in 𝒰, ∀ c x, ‖(R.cc i c).at' x‖ ≤ Real.exp (-2 * Real.pi * 2) := eventually_all.2 fun c => eventually_all.2 fun x =>
    ((R.at_lim c x).norm.eventually (gt_mem_nhds (by rw [norm_zero]; exact Real.exp_pos _))).mono fun i h => h.le
  refine ⟨a, a', u', core, core₀, ha, key.mono fun i h => (hau i h.2).1, hread, h1, ?_, fun y hy => (h3 y hy).trans ?_⟩
  · filter_upwards [h2, hread, hsmall] with i h4 h5 h6 y hy
    exact (h4 y hy).trans (h5.2 y (mem_dom_of_notMem_deep 𝓕.𝔅 h6 hy)).symm
  · exact (hv.1 y fun h => hy (pts_subset_deep 𝓕.𝔅 ((mem_pts_iff hB).2 (Or.inl h)))).symm

end DomRep

end SFT
