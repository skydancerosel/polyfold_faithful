import SFT.Building.StraightenDomain
import SFT.Building.TransitionNodes

/-!
# The glued maps of a building, read on the surface with straightened necks

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8, 10 and 11.2; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.55 and the proof of Theorem 3.13.

`𝓕` is a uniformizing family of buildings, `Y_c` a component of its surface, and `ϑ_y` are the maps of `VaryGluing`, `y = (τ, (a, v))`: they map the surface `Y_c`, with the coordinates `h_x` at the nodal points, onto the glued surface.
The glued map `w_p` of the parameter `p` is read on `Y_c`: `u_z(q) = w_p(ϑ_y(q))`, `z = (τ, p)`, shifted by the height of a floor.

* `splitPar`, `splitVal`: the parameter `y` and the map `u_z`.
* `eventually_splitVal`: the value is that of `w_p` at a representative of `ϑ_y(q)`.
* **`surfScAt_splitVal`**: `(z, q') ↦ u_z(j(q'))` is sc-smooth near all points which are neither punctures nor nodal points, for a local diffeomorphism `j`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Fintype I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P F₀ : Set (NodedSurface.sigma Y).S}
  {𝓕 : BuildingFamily B P F₀} {L : BaseLoops B N} {β : ℝ → ℝ} {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {c : I} {OΛ : Set (Λ × (𝓕.T.F c).𝔡.E)}
  {D : NodalDiscs (Y c) (Λ × (𝓕.T.F c).𝔡.E) OΛ} {τ₀ : Λ}

/-- A point which is not nodal is not in small discs. -/
theorem exists_small_radius {X : NodalSurface 0} (𝒟 : SmallDiskStructure X) {q : X.S} (hq : ∀ x : nodalPts X, q ≠ x.1) : ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 ∧ ∀ x, q ∉ 𝒟.cdisk x r₀ := by
  have h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x, q ∉ 𝒟.cdisk x r := eventually_all.2 fun x => by
    by_cases hx : q ∈ (𝒟.chart x).source
    · have h0 : 0 < ‖𝒟.chart x q‖ := norm_pos_iff.2 fun h => hq x ((𝒟.chart x).injOn hx (𝒟.self_mem_cdisk x zero_le_one).1 (h.trans (𝒟.zero x).symm))
      filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds h0)] with r hr h using absurd h.2 (not_le.2 hr)
    · exact Eventually.of_forall fun r h => hx h.1
  obtain ⟨r, h1, h2⟩ := (h.and (Ioc_mem_nhdsGT one_pos)).exists
  exact ⟨r, h2.1, h2.2, h1⟩

/-- The parameters `(τ, p)`. -/
abbrev BuildingFamily.TSp (𝓕 : BuildingFamily B P F₀) (Λ : Type) [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] (N : ℕ) (hB : B.IsBuilding 3 (δ.δ 0).δ) : ScBanach := (ScBanach.const Λ).prod (𝓕.PSp N hB)

/-- The parameter `y = (τ, (a, v))` of the component `Y_c`. -/
def splitPar (𝓕 : BuildingFamily B P F₀) (c : I) (z : Λ × (𝓕.PSp N hB) 0) : Λ × (𝓕.T.F c).Param := (z.1, 𝓕.famPar z.2 c)

variable (L β) in
/-- **The glued map on the surface `Y_c`**, shifted by the height of the floor `i`. -/
def splitVal (S : VaryGluing (𝓕.T.F c) D τ₀) (i : Fin (B.top + 1)) (z : Λ × (𝓕.PSp N hB) 0) (q : (Y c).S) : Tgt N :=
  tShift (-gluedShift z.2.1.1 i) (vecGlue (𝓕.T.F c).𝒟 ((𝓕.T.F c).c .exponential (S.o (splitPar 𝓕 c z))) β (fun y => shiftedMap 𝓕.𝔅 L z.2.1 ⟨c, y⟩) (S.map (splitPar 𝓕 c z) q))

variable (S : VaryGluing (𝓕.T.F c) D τ₀) {p₀ : (𝓕.PSp N hB) 0}

theorem continuousAt_splitPar (hp : p₀.1 ∈ glueOpen hB) : ContinuousAt (splitPar (Λ := Λ) 𝓕 c) (τ₀, p₀) :=
  continuousAt_fst.prodMk (ContinuousAt.comp (g := fun p : (𝓕.PSp N hB) 0 => 𝓕.famPar p c) (f := fun z : Λ × (𝓕.PSp N hB) 0 => z.2) (x := (τ₀, p₀)) (𝓕.continuousAt_famPar hp c) continuousAt_snd)

theorem isScSmooth_splitPar {O : Set (Λ × (𝓕.PSp N hB) 0)} (hO : IsOpen O) (hg : ∀ z ∈ O, GlueReg z.2.1) :
    IsScSmooth (E := 𝓕.TSp Λ N hB) (F := ScBanach.const (Λ × (𝓕.T.F c).Param)) O (splitPar 𝓕 c) := by
  have hd := isScDomain_open (X := 𝓕.TSp Λ N hB) hO
  have h1 : IsScSmooth (E := 𝓕.TSp Λ N hB) (F := ScBanach.const Λ) O fun z => z.1 := (ScBanach.fstOp (ScBanach.const Λ) (𝓕.PSp N hB)).isScSmooth hd
  have h2 : IsScSmooth (E := 𝓕.TSp Λ N hB) (F := 𝓕.PSp N hB) O fun z => z.2 := (ScBanach.prodSndOp (ScBanach.const Λ) (𝓕.PSp N hB)).isScSmooth hd
  have h3 : IsScSmooth (E := 𝓕.TSp Λ N hB) (F := GSp δ hB N) O fun z => z.2.1 :=
    IsScSmooth.comp hd (isScDomain_univ _) ((ScBanach.fstOp (GSp δ hB N) (ScBanach.const 𝓕.DefPar)).isScSmooth (isScDomain_univ _)) h2 (mapsTo_univ _ _)
  have h4 : IsScSmooth (E := 𝓕.TSp Λ N hB) (F := ScBanach.const 𝓕.DefPar) O fun z => z.2.2 :=
    IsScSmooth.comp hd (isScDomain_univ _) ((ScBanach.prodSndOp (GSp δ hB N) (ScBanach.const 𝓕.DefPar)).isScSmooth (isScDomain_univ _)) h2 (mapsTo_univ _ _)
  have h5 := isScSmooth_glPar_piece hd h3 hg c
  have h6 : IsScSmooth (E := 𝓕.TSp Λ N hB) (F := ScBanach.const (𝓕.T.F c).𝔡.E) O fun z => z.2.2 c := isScSmooth_contDiff_comp hd h4 (g := fun v : 𝓕.DefPar => v c) (ContinuousLinearMap.proj (R := ℝ) c : 𝓕.DefPar →L[ℝ] (𝓕.T.F c).𝔡.E).contDiff
  exact isScSmooth_pairConst hd h1 (isScSmooth_pairConst hd h5 h6)

/-- **The value at a representative.** -/
theorem eventually_splitVal (hβ : IsCutoff β) (hp : GlueReg p₀.1) (hO : ∀ c, 𝓕.famPar p₀ c ∈ (𝓕.T.F c).O) (h0 : 𝓕.famPar p₀ c = 0) :
    ∀ᶠ z : Λ × (𝓕.PSp N hB) 0 in 𝓝 (τ₀, p₀), GlueReg z.2.1 ∧ (∀ c, 𝓕.famPar z.2 c ∈ (𝓕.T.F c).O) ∧ S.o (splitPar 𝓕 c z) = 𝓕.parO z.2 c ∧
      ∀ i, ∀ q : (Y c).S, ∀ y ∈ (𝓕.T.F c).𝒟.dom ((𝓕.T.F c).c .exponential (S.o (splitPar 𝓕 c z))), (𝓕.T.F c).𝒟.proj ((𝓕.T.F c).c .exponential (S.o (splitPar 𝓕 c z))) y = S.map (splitPar 𝓕 c z) q →
        splitVal L β S i z q = tShift (-gluedShift z.2.1.1 i) (repVal 𝓕.𝔅 L β z.2.1 ⟨c, y⟩) := by
  have h1 : Tendsto (fun z : Λ × (𝓕.PSp N hB) 0 => z.2) (𝓝 (τ₀, p₀)) (𝓝 p₀) := continuousAt_snd
  have h2 : Tendsto (fun z : Λ × (𝓕.PSp N hB) 0 => z.2.1) (𝓝 (τ₀, p₀)) (𝓝 p₀.1) := (continuous_fst.tendsto p₀).comp h1
  have h3 := (continuousAt_splitPar (Λ := Λ) (c := c) (τ₀ := τ₀) hp.mem).tendsto
  rw [show splitPar 𝓕 c (τ₀, p₀) = (τ₀, 0) from Prod.ext rfl h0] at h3
  filter_upwards [h2.eventually hp.eventually, h1.eventually (𝓕.eventually_famPar_mem_of_mem hp.mem hO), h3.eventually S.o_val] with z a b d
  have e : S.o (splitPar 𝓕 c z) = 𝓕.parO z.2 c := Subtype.ext (d.trans (optO_val _ (b c)).symm)
  refine ⟨a, b, e, fun i q y hy hq => ?_⟩
  rw [splitVal, ← hq]
  refine congrArg (tShift _) ?_
  have key : ∀ o : (𝓕.T.F c).O, o = 𝓕.parO z.2 c → y ∈ (𝓕.T.F c).𝒟.dom ((𝓕.T.F c).c .exponential o) →
      vecGlue (𝓕.T.F c).𝒟 ((𝓕.T.F c).c .exponential o) β (fun y => shiftedMap 𝓕.𝔅 L z.2.1 ⟨c, y⟩) ((𝓕.T.F c).𝒟.proj ((𝓕.T.F c).c .exponential o) y) = repVal 𝓕.𝔅 L β z.2.1 ⟨c, y⟩ := by
    rintro _ rfl hy
    exact gval_proj hβ a b hy
  exact key _ e hy

/-- **The maps `u_z` are sc-smooth near the points of the core**, also after the composition with a local diffeomorphism `j`, for arbitrary weights. -/
theorem surfScAt_splitVal {m : ℕ} {S' : NodalSurface m} {j : S'.S → (Y c).S} (hβ : IsCutoff β) (hp : GlueReg p₀.1) (hO : ∀ c, 𝓕.famPar p₀ c ∈ (𝓕.T.F c).O) (h0 : 𝓕.famPar p₀ c = 0)
    {w : ℕ → ℝ} {w0 : 0 ≤ w 0} {wmono : StrictMono w} {q₀ : S'.S} (hj : ∀ᶠ q in 𝓝 q₀, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ j q) (hji : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) j q₀))
    (hn : (⟨c, j q₀⟩ : (NodedSurface.sigma Y).S) ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts) {i : Fin (B.top + 1)} (hi : i = flo hB ⟨c, j q₀⟩) :
    SurfScAt (A := E2) (E := Tgt N) (X := 𝓕.TSp Λ N hB) w w0 wmono (fun z q => splitVal L β S i z (j q)) (τ₀, p₀) q₀ := by
  subst hi
  have hnod : ∀ x : nodalPts (Y c), j q₀ ≠ x.1 := fun x h => hn (Or.inr (mem_nodalPts_sigma.2 (h ▸ x.2)))
  -- a radius for which the point is not in the discs
  obtain ⟨r₀, hr, hr1, hr2⟩ : ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 ∧ ∀ x, j q₀ ∉ (𝓕.T.F c).𝒟.cdisk x r₀ := exists_small_radius _ hnod
  obtain ⟨θ, t1, -, t3⟩ := S.core r₀ hr hr1
  have hcj : ContinuousAt j q₀ := hj.self_of_nhds.continuousAt
  have near : ∀ᶠ q in 𝓝 (j q₀), ∀ x, q ∉ (𝓕.T.F c).𝒟.disk x r₀ := eventually_all.2 fun x =>
    Filter.mem_of_superset ((isClosed_cdisk x hr1).isOpen_compl.mem_nhds (hr2 x)) fun q hq h => hq (disk_subset_cdisk _ _ h)
  have ev := eventually_splitVal (L := L) (β := β) S hβ hp hO h0
  obtain ⟨O, hOs, hOo, hO₀⟩ := _root_.mem_nhds_iff.1 (ev.mono fun z h => h.1)
  have e0 : splitPar 𝓕 c (τ₀, p₀) = (τ₀, 0) := Prod.ext rfl h0
  have hd := isScDomain_open (X := 𝓕.TSp Λ N hB) hOo
  have hv : IsScSmooth (E := 𝓕.TSp Λ N hB) (F := GSp δ hB N) O fun z => z.2.1 :=
    IsScSmooth.comp hd (isScDomain_univ _) ((ScBanach.fstOp (GSp δ hB N) (ScBanach.const 𝓕.DefPar)).isScSmooth (isScDomain_univ _)) ((ScBanach.prodSndOp (ScBanach.const Λ) (𝓕.PSp N hB)).isScSmooth hd) (mapsTo_univ _ _)
  have hθ0 : ∀ᶠ q in 𝓝 q₀, θ (splitPar 𝓕 c (τ₀, p₀), j q) = j q := by
    filter_upwards [hcj.eventually near] with q hq
    rw [e0]; exact t3.self_of_nhds rfl _ hq
  have k1 : SurfScAt (A := E2) (E := Tgt N) (X := 𝓕.TSp Λ N hB) w w0 wmono (fun (z : Λ × (𝓕.PSp N hB) 0) (q : (Y c).S) => tShift (-gluedShift z.2.1.1 (flo hB ⟨c, j q₀⟩)) (repVal 𝓕.𝔅 L β z.2.1 ⟨c, q⟩)) (τ₀, p₀) (j q₀) := surfScAt_repVal (w := w) (w0 := w0) (wmono := wmono) (𝔅 := 𝓕.𝔅) (L := L) (Z := 𝓕.TSp Λ N hB) hβ hOo hO₀ hv (fun z hz => hOs hz) (c := c) (q := j q₀) (b := flo hB ⟨c, j q₀⟩) (by
    refine (mem_dom_iff_member hp hO).2 ?_
    have h1 := (t1.self_of_nhds _ near.self_of_nhds).2.2.1
    rw [t3.self_of_nhds rfl _ near.self_of_nhds] at h1
    have h2 := ev.self_of_nhds.2.2.1
    rw [e0] at h2
    rw [h2] at h1
    exact h1) hn rfl
  have k2 := surfScAt_newMap (δ := w) (h0 := w0) (hmono := wmono) (X := 𝓕.TSp Λ N hB) (N := N) (x₀ := (τ₀, p₀)) (φ := fun y : (Λ × (𝓕.T.F c).Param) × S'.S => θ (y.1, j y.2)) hOo hO₀ (isScSmooth_splitPar (c := c) hOo fun z hz => hOs hz) (σ := fun _ => 0) (isScSmooth_const_val hd (0 : ℝ))
    (v := fun (z : Λ × (𝓕.PSp N hB) 0) (q : (Y c).S) => tShift (-gluedShift z.2.1.1 (flo hB ⟨c, j q₀⟩)) (repVal 𝓕.𝔅 L β z.2.1 ⟨c, q⟩)) (y₁ := q₀) (by rw [hθ0.self_of_nhds]; exact k1) (by
      rw [e0]
      filter_upwards [(continuousAt_fst (p := ((τ₀, (0 : (𝓕.T.F c).Param)), q₀))).eventually t1, (continuousAt_snd (p := ((τ₀, (0 : (𝓕.T.F c).Param)), q₀))).eventually hj, (continuousAt_snd (p := ((τ₀, (0 : (𝓕.T.F c).Param)), q₀))).eventually (hcj.eventually near)] with y a b d
      exact ContMDiffAt.comp (g := θ) (f := fun y : (Λ × (𝓕.T.F c).Param) × S'.S => (y.1, j y.2)) y (a _ d).1 (contMDiffAt_fst.prodMk (ContMDiffAt.comp y b contMDiffAt_snd))) (by
      have h5 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => θ (splitPar 𝓕 c (τ₀, p₀), j y)) q₀ = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) j q₀ := Filter.EventuallyEq.mfderiv_eq hθ0
      exact h5 ▸ hji)
  refine k2.congr ?_
  have cs := (continuousAt_splitPar (Λ := Λ) (c := c) (τ₀ := τ₀) hp.mem).tendsto
  rw [e0] at cs
  filter_upwards [(continuousAt_fst (p := ((τ₀, p₀), q₀))).eventually (cs.eventually t1), (continuousAt_fst (p := ((τ₀, p₀), q₀))).eventually ev, (continuousAt_snd (p := ((τ₀, p₀), q₀))).eventually (hcj.eventually near)] with z a b d
  have h1 := a _ d
  rw [neg_zero, b.2.2.2 _ _ _ h1.2.2.1 h1.2.2.2.1]
  exact Prod.ext (add_zero _) rfl

end SFT
