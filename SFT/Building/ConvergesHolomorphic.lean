import SFT.Building.ConvergesPoints
import SFT.Building.ConvergesMaps
import SFT.Building.CRSection
import SFT.Building.ConvergesCore

/-!
# The maps of convergent holomorphic buildings converge with all derivatives

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, Geom. Topol. 7 (2003), 7.3 (CHC1, CHC2) and 10.2; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field
Theory* (arXiv 1808.07147), Lecture 10 and Theorem 11.3; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.2.

* **`BuildingData.IsBuilding.cylHol`**: a `J̃`-holomorphic building of class `H³` is smooth off the punctures and the nodal points.
* `eventually_prod_of_seq`: a statement holds near a point if it holds along all sequences which converge to the point.
* **`DomRep.eventually_cylHol`**: the maps of the `B_n`, read on `S`, are `J̃`-holomorphic for the structures of the family.
* **`DomRep.smoothConv`**: they converge to the map of `B` with all derivatives, at every point which is neither a nodal point nor a puncture. The hypotheses are the convergence of the values in `GeometricLim` and that the
  buildings are holomorphic.
* `smoothConvAt_sigma`: the convergence on a disjoint union.
* **`DomRep.exists_core`**: off the parts `{s ≥ 2}` of the discs the maps, with the shifts of the floors, agree with elements of the space of maps of level `0` which converge.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n}

/-! ## 1. Interior smoothness -/

/-- **Holomorphic buildings are smooth** off the punctures and the nodal points. -/
theorem BuildingData.IsBuilding.cylHol {X : NodedSurface} {B : BuildingData H X} {δ : OrbitsStar H → ℝ} (hB : B.IsBuilding 3 δ) (J : H.CompatibleJ)
    (hh : ∀ x ∉ B.punct, x ∉ X.nodalPts → ∀ v, X.tmap B.a B.u x (X.j.J x v) = J.Jtilde (B.u x) (X.tmap B.a B.u x v)) {y : X.S} (hy : y ∉ B.punct) (hy' : y ∉ X.nodalPts) :
    CylHol J.Jtilde X.j B.a B.u y := by
  set Z := B.punct ∪ X.nodalPts with hZ
  have hZo : IsOpen Zᶜ := (hB.finite_punct.union X.finite_nodalPts).isClosed.isOpen_compl
  have hZ' : ∀ z ∈ Zᶜ, z ∉ B.punct ∧ z ∉ X.nodalPts := fun z hz => not_or.1 hz
  have hop : IsOpen B.punctᶜ := hB.finite_punct.isClosed.isOpen_compl
  have hc : ∀ z ∈ Zᶜ, ContinuousAt B.a z ∧ ContinuousAt B.u z := fun z hz =>
    ⟨hB.continuousOn_a.continuousAt (hop.mem_nhds (hZ' z hz).1), hB.continuousOn_u.continuousAt (hop.mem_nhds (hZ' z hz).1)⟩
  have h0 : ∀ z ∈ Zᶜ, crForm Z J.Jtilde B.a B.u z = 0 := fun z hz => ContinuousLinearMap.ext fun v => by
    rw [crForm_of_notMem hz, hh z (hZ' z hz).1 (hZ' z hz).2, show J.Jtilde (B.u z) (J.Jtilde (B.u z) _) = _ from J.toCylJ.sq (B.u z) _, add_neg_cancel, smul_zero]; rfl
  have key : ∀ k, ∀ z ∈ Zᶜ, X.IsHlocNear (F := ℝ) (3 + k) B.a z ∧ X.IsHlocNear (F := E) (3 + k) B.u z := by
    intro k
    induction k with
    | zero => exact fun z hz => hB.regular z (hZ' z hz).1 (hZ' z hz).2
    | succ k ih =>
      intro z hz
      obtain ⟨φ, x, h1, -, -, h2, h3⟩ := NodedSurface.exists_shifted_chart z (hZo.mem_nhds hz)
      have h4 : ∀ᶠ w in 𝓝 z, w ∈ Zᶜ := hZo.mem_nhds hz
      refine isHlocNear_succ (Z := Z) (Nat.le_add_right 3 k) J.toCylJ.smooth J.toCylJ.sq h1 h2 (by rw [h3]; exact_mod_cast (Real.exp_pos _).ne') h4 (h4.mono hc) (h4.mono ih) ?_
      filter_upwards [h4] with w hw c f _
      refine hloc_congr (hloc_const (0 : ℝ)) ?_
      filter_upwards [hZo.mem_nhds hw] with w' hw'
      exact (congrArg (fun T : E2 →L[ℝ] ℝ × E => dTest c f (B.u w') (T (X.ds φ w'))) (h0 w' hw')).trans (map_zero _) |>.symm
  have hyZ : y ∈ Zᶜ := fun h => h.elim hy hy'
  have h5 : ∀ᶠ z in 𝓝 y, z ∈ Zᶜ := hZo.mem_nhds hyZ
  exact ⟨contMDiffAt_of_hloc (h5.mono fun z hz => (hc z hz).1) fun k => ⟨3 + k, by omega, (key k y hyZ).1⟩,
    contMDiffAt_of_hloc (h5.mono fun z hz => (hc z hz).2) fun k => ⟨3 + k, by omega, (key k y hyZ).2⟩, hh y hy hy'⟩

/-- The map on a piece of a disjoint union. -/
theorem CylHol.piece {I : Type} [Finite I] {X : I → NodalSurface 0} {J : Q → ℝ × E →L[ℝ] ℝ × E} {a : (NodedSurface.sigma X).S → ℝ} {u : (NodedSurface.sigma X).S → Q} {c : I} {y : (X c).S}
    (h : CylHol J (NodedSurface.sigma X).j a u (inc X c y)) : CylHol J (X c).j (fun y => a (inc X c y)) (fun y => u (inc X c y)) y := by
  refine CylHol.comp (f := inc X c) h (contMDiff_sigmaMk (M := fun c => (X c).S) c y) fun v => ?_
  have e := mfderiv_sigmaMk (J₀ := 𝓘(ℝ, E2)) (M := fun c => (X c).S) c y
  exact (congrArg (fun T : E2 →L[ℝ] E2 => T ((X c).j.J y v)) e).trans (congrArg (fun T : E2 →L[ℝ] E2 => (X c).j.J y (T v)) e).symm

/-! ## 2. The maps of the `B_n` on `S` -/

/-- **Statements which hold along all sequences `p_n → q` hold near `q`.** -/
theorem eventually_prod_of_seq {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {S : Type*} [TopologicalSpace S] {P : ℕ → S → Prop} {q : S} [(𝓝 q).IsCountablyGenerated]
    (h : ∀ p : ℕ → S, Tendsto p 𝒰 (𝓝 q) → ∀ᶠ n in 𝒰, P n (p n)) : ∀ᶠ x in 𝒰 ×ˢ 𝓝 q, P x.1 x.2 :=
  tendsto_nhds_true.1 (tendsto_prod_of_seq h𝒰 (z := True) fun p hp => tendsto_nhds_true.2 (h p hp))

variable {𝒰 : Ultrafilter ℕ} {I : Type} [Fintype I] {X : I → NodalSurface 0} {𝒟 : ∀ c, SmallDiskStructure (X c)}
  {Z : ℕ → I → NodalSurface 0} {δ₀ : OrbitsStar H → ℝ} {B : BuildingData H (NodedSurface.sigma X)}
  {Φ : ∀ c, Degeneration 𝒰 (𝒟 c) fun n => Z n c} {Bn : ∀ n, BuildingData H (NodedSurface.sigma (Z n))} {P F₀ : Set (NodedSurface.sigma X).S}
  {Λ : GeometricLim Φ B Bn} {𝓕 : BuildingFamily B P F₀} (R : DomRep Λ 𝓕) {c : I} {q : (X c).S} {J : H.CompatibleJ}

namespace DomRep

/-- Points near a point which is not nodal belong to the glued surfaces. -/
theorem eventually_dom (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (hq : q ∉ General.nodalPts (X c)) : ∀ᶠ x in 𝒰 ×ˢ 𝓝 q, x.2 ∈ (𝓕.𝔅.𝒟 c).dom (R.cc x.1 c) := by
  have := countable_nhds (X c) q
  refine eventually_prod_of_seq (P := fun n y => y ∈ (𝓕.𝔅.𝒟 c).dom (R.cc n c)) h𝒰 fun p hp => ?_
  exact mem_dom_of_tendsto (R.rep c).c_lim hp (fun x h => absurd rfl h) hq

/-- **The maps of the `B_n` on `S` are holomorphic** for the structures of the family. -/
theorem eventually_cylHol (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (hBn : ∀ n, (Bn n).IsBuilding 3 δ₀)
    (hh : ∀ n, ∀ x ∉ (Bn n).punct, x ∉ (NodedSurface.sigma (Z n)).nodalPts → ∀ v, (NodedSurface.sigma (Z n)).tmap (Bn n).a (Bn n).u x ((NodedSurface.sigma (Z n)).j.J x v) =
      J.Jtilde ((Bn n).u x) ((NodedSurface.sigma (Z n)).tmap (Bn n).a (Bn n).u x v)) (hq : q ∉ General.nodalPts (X c)) (hq' : inc X c q ∉ B.punct) :
    ∀ᶠ x in 𝒰 ×ˢ 𝓝 q, CylHol J.Jtilde ((𝓕.S.G c).𝔡.j (R.v x.1 c)) (fun y => (Bn x.1).a (inc (Z x.1) c (R.pt x.1 c y))) (fun y => (Bn x.1).u (inc (Z x.1) c (R.pt x.1 c y))) x.2 := by
  have := countable_nhds (X c) q
  have h1 : ∀ᶠ x in 𝒰 ×ˢ 𝓝 q, inc (Z x.1) c (R.pt x.1 c x.2) ∉ (Bn x.1).punct := by
    refine eventually_prod_of_seq (P := fun n y => inc (Z n) c (R.pt n c y) ∉ (Bn n).punct) h𝒰 fun p hp => ?_
    by_contra hcon
    have h2 := Ultrafilter.eventually_not.2 hcon
    exact hq' (Λ.punct_near c _ q (R.near_of_notMem hq hp) (h2.mono fun n hn => not_not.1 hn)).1
  have h2 : ∀ᶠ y in 𝓝 q, y ∉ General.nodalPts (X c) := ((p1so_special_finite (X c)).subset subset_union_right).isClosed.isOpen_compl.mem_nhds hq
  filter_upwards [h1, R.eventually_dom h𝒰 hq, tendsto_snd.eventually h2, tendsto_fst.eventually (R.rep c).iso] with ⟨n, y⟩ a1 a2 a3 ⟨hk, e, he⟩
  have hψ : R.ψ n c = e.φ := funext fun p => (he p).symm
  have a4 : R.pt n c y ∉ General.nodalPts (Z n c) := fun h => by
    have h3 : e.φ ((𝓕.𝔅.𝒟 c).proj (R.cc n c) y) ∈ General.nodalPts (Z n c) := by rw [he]; exact h
    have h4 := (nodalMap e.symm ⟨_, h3⟩).2
    rw [nodalMap_coe] at h4
    exact proj_notMem_nodalPts hk a2 a3 ((congrArg (· ∈ General.nodalPts _) (e.φ.symm_apply_apply ((𝓕.𝔅.𝒟 c).proj (R.cc n c) y))).mp h4)
  have h3 := ((hBn n).cylHol J (hh n) a1 fun h => a4 (mem_nodalPts_sigma.1 h)).piece
  have k1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ ((𝓕.𝔅.𝒟 c).proj (R.cc n c)) y := GluingRel.contMDiffAt_proj (G := (𝓕.𝔅.𝒟 c).plumb (R.cc n c)) a2
  have k2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (R.ψ n c) ((𝓕.𝔅.𝒟 c).proj (R.cc n c) y) := by rw [hψ]; exact e.φ.contMDiff _
  refine CylHol.comp (f := R.pt n c) h3 (k2.comp y k1) fun v => ?_
  have k3 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (R.pt n c) y = _ := mfderiv_comp y (k2.mdifferentiableAt (by simp)) (k1.mdifferentiableAt (by simp))
  have k4 : ∀ w : E2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (R.pt n c) y : E2 →L[ℝ] E2) w =
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) e.φ ((𝓕.𝔅.𝒟 c).proj (R.cc n c) y) : E2 →L[ℝ] E2) (((𝓕.𝔅.𝒟 c).plumb (R.cc n c)).dproj y w) := fun w => by
    rw [k3, ← hψ]; rfl
  rw [k4, k4, proj_holo hk a2]
  have k5 := congrArg (fun T : E2 →L[ℝ] E2 => T (((𝓕.𝔅.𝒟 c).plumb (R.cc n c)).dproj y v)) (e.holo ((𝓕.𝔅.𝒟 c).proj (R.cc n c) y))
  refine k5.trans ?_
  have k6 : e.φ ((𝓕.𝔅.𝒟 c).proj (R.cc n c) y) = R.pt n c y := he _
  rw [← k6]; rfl

/-- **The maps converge with all derivatives** at the points which are neither nodal points nor punctures. -/
theorem smoothConv (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (hB : B.IsBuilding 3 δ₀) (hBn : ∀ n, (Bn n).IsBuilding 3 δ₀)
    (hh₀ : ∀ x ∉ B.punct, x ∉ (NodedSurface.sigma X).nodalPts → ∀ v, (NodedSurface.sigma X).tmap B.a B.u x ((NodedSurface.sigma X).j.J x v) = J.Jtilde (B.u x) ((NodedSurface.sigma X).tmap B.a B.u x v))
    (hh : ∀ n, ∀ x ∉ (Bn n).punct, x ∉ (NodedSurface.sigma (Z n)).nodalPts → ∀ v, (NodedSurface.sigma (Z n)).tmap (Bn n).a (Bn n).u x ((NodedSurface.sigma (Z n)).j.J x v) =
      J.Jtilde ((Bn n).u x) ((NodedSurface.sigma (Z n)).tmap (Bn n).a (Bn n).u x v)) (hq : q ∉ General.nodalPts (X c)) (hq' : inc X c q ∉ B.punct) :
    SmoothConvAt E2 ℝ 𝒰 (fun n y => (Bn n).a (inc (Z n) c (R.pt n c y)) - Λ.s (B.floor (inc X c q)) n) (fun y => B.a (inc X c y)) q ∧
      SmoothConvAt E2 E 𝒰 (fun n y => (Bn n).u (inc (Z n) c (R.pt n c y))) (fun y => B.u (inc X c y)) q := by
  have h1 : ∀ᶠ y in 𝓝 q, y ∉ General.nodalPts (X c) := ((p1so_special_finite (X c)).subset subset_union_right).isClosed.isOpen_compl.mem_nhds hq
  have h2 : ∀ᶠ y in 𝓝 q, inc X c y ∉ B.punct := (continuous_piece c).continuousAt.eventually (hB.finite_punct.isClosed.isOpen_compl.mem_nhds hq')
  have h3 : ∀ᶠ y in 𝓝 q, B.floor (inc X c y) = B.floor (inc X c q) := (continuous_piece c).continuousAt.eventually (hB.isShape.floor_const.eventually_eq (inc X c q))
  refine smoothConv_of_cylHol J.toCylJ.smooth J.toCylJ.sq (R.rep c).k_lim ((R.eventually_cylHol h𝒰 hBn hh hq hq').mono fun x hx => hx.sub_const _) ?_ ?_ ?_
  · filter_upwards [h1, h2] with y a b using (hB.cylHol J hh₀ b fun h => a (mem_nodalPts_sigma.1 h)).piece
  · filter_upwards [h1, h2, h3] with y a b d
    rw [← d]; exact R.tendsto_a h𝒰 a b
  · filter_upwards [h1, h2] with y a b using R.tendsto_u h𝒰 a b

end DomRep

/-- **Convergence on a disjoint union** is convergence on the pieces. -/
theorem smoothConvAt_sigma {ι : Type} {l : Filter ι} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ι → (NodedSurface.sigma X).S → F} {g : (NodedSurface.sigma X).S → F}
    (h : SmoothConvAt E2 F l (fun i y => f i (inc X c y)) (fun y => g (inc X c y)) q) : SmoothConvAt E2 F l f g (inc X c q) := by
  obtain ⟨φ, hφ, hqφ, -⟩ := p1so_exists_holChart (X c) q
  have h1 : ∀ p : (X c).S, sigmaChart c φ (inc X c p) = φ p := fun p => sigmaChart_apply c φ p
  have h2 : ∀ z, (sigmaChart c φ).symm z = inc X c (φ.symm z) := fun z => sigmaChart_symm c φ z
  refine smoothConvAt_of_read (sigmaChart c φ) (OpenPartialHomeomorph.refl F) ?_ (mem_univ _) ?_ (fun _ _ => contMDiffAt_id) ?_ (Eventually.of_forall fun _ => mem_univ _) ?_
  · rw [sigmaChart_source]; exact mem_image_of_mem _ hqφ
  · rw [sigmaChart_source]
    rintro _ ⟨p, hp, rfl⟩
    exact (contMDiffAt_sigma_iff (M := fun c => (X c).S)).2 ((hφ.smooth p hp).congr_of_eventuallyEq (Eventually.of_forall fun z => h1 z))
  · exact (continuousAt_sigma_iff (M := fun c => (X c).S)).2 h.cont
  · have h4 : SmoothConvAt ℂ E2 l (fun _ => φ.symm) φ.symm (φ q) := smoothConvAt_const (Filter.mem_of_superset (φ.open_target.mem_nhds (φ.map_source hqφ)) fun z hz => hφ.smooth_symm z hz)
    have e : φ.symm (φ q) = q := φ.left_inv hqφ
    have h3 := smoothConvAt_iff_pointJetConv.1 (SmoothConvAt.comp (g := φ.symm) (x := φ q) (by rw [e]; exact h) h4)
    rw [h1]
    exact h3.congr (Eventually.of_forall fun p => by simp only [OpenPartialHomeomorph.refl_apply, h2]; rfl) (Eventually.of_forall fun p => by simp only [OpenPartialHomeomorph.refl_apply, h2]; rfl)

/-- Pairs of maps into vector spaces. -/
theorem smoothConvAt_prodMk {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] {ι : Type} {l : Filter ι} {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ι → M → F} {f₀ : M → F} {g : ι → M → G} {g₀ : M → G} {x : M} (hf : SmoothConvAt E2 F l f f₀ x) (hg : SmoothConvAt E2 G l g g₀ x) :
    SmoothConvAt E2 (F × G) l (fun i y => (f i y, g i y)) (fun y => (f₀ y, g₀ y)) x := by
  have j1 := hf.jet
  have j2 := hg.jet
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply] at j1 j2
  refine ⟨hf.cont.prodMk hg.cont, hf.tendsto.prodMk_nhds hg.tendsto, ?_⟩
  have h : ∀ x : F × G, (chartAt (F × G) x : F × G → F × G) = id := fun x => by rw [chartAt_self_eq]; rfl
  rw [show (fun n y => chartAt (F × G) (f₀ x, g₀ x) (f n ((chartAt E2 x).symm y), g n ((chartAt E2 x).symm y))) = fun n y => (f n ((chartAt E2 x).symm y), g n ((chartAt E2 x).symm y)) from
    funext fun n => funext fun y => congrFun (h _) _, show (fun y => chartAt (F × G) (f₀ x, g₀ x) (f₀ ((chartAt E2 x).symm y), g₀ ((chartAt E2 x).symm y))) = fun y => (f₀ ((chartAt E2 x).symm y), g₀ ((chartAt E2 x).symm y)) from
    funext fun y => congrFun (h _) _]
  exact j1.prodMk j2

/-! ## 3. The core -/

namespace DomRep

/-- **The maps of the `B_n` on `S`**, with the shifts of the floors: `(a_n - s_j(n), Ψ ∘ u_n)`. -/
def readS (R : DomRep Λ 𝓕) {V : Type} (Ψ : Q → V) (n : ℕ) (y : (NodedSurface.sigma X).S) : ℝ × V :=
  ((Bn n).a (inc (Z n) y.1 (R.pt n y.1 y.2)) - Λ.s (B.floor y) n, Ψ ((Bn n).u (inc (Z n) y.1 (R.pt n y.1 y.2))))

variable {δ : WeightSequence J}

/-- **Convergence of the maps on the core.** -/
theorem exists_core (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (hB : B.IsBuilding 3 (δ.δ 0).δ) (hBn : ∀ n, (Bn n).IsBuilding 3 (δ.δ 0).δ)
    (hh₀ : ∀ x ∉ B.punct, x ∉ (NodedSurface.sigma X).nodalPts → ∀ v, (NodedSurface.sigma X).tmap B.a B.u x ((NodedSurface.sigma X).j.J x v) = J.Jtilde (B.u x) ((NodedSurface.sigma X).tmap B.a B.u x v))
    (hh : ∀ n, ∀ x ∉ (Bn n).punct, x ∉ (NodedSurface.sigma (Z n)).nodalPts → ∀ v, (NodedSurface.sigma (Z n)).tmap (Bn n).a (Bn n).u x ((NodedSurface.sigma (Z n)).j.J x v) =
      J.Jtilde ((Bn n).u x) ((NodedSurface.sigma (Z n)).tmap (Bn n).a (Bn n).u x v)) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {Ψ : Q → V}
    (hΨ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ Ψ) (hℓ : 2 ≤ 3) :
    ∃ (v : ℕ → ((endSystem δ hB).sp (ℝ × V) 3 hℓ) 0) (v₀ : ((endSystem δ hB).sp (ℝ × V) 3 hℓ) 0), Tendsto v 𝒰 (𝓝 v₀) ∧
      (∀ᶠ n in 𝒰, ∀ y ∉ deep 𝓕.𝔅 hB 2, (endSystem δ hB).ev (ℝ × V) hℓ 0 y (v n) = R.readS Ψ n y) ∧ ∀ y ∉ deep 𝓕.𝔅 hB 2, (endSystem δ hB).ev (ℝ × V) hℓ 0 y v₀ = (B.a y, Ψ (B.u y)) := by
  have hp : ∀ y ∉ (endSystem δ hB).pts, y ∉ B.punct ∧ y.2 ∉ General.nodalPts (X y.1) := fun y hy =>
    ⟨fun h => hy ((mem_pts_iff hB).2 (Or.inl h)), fun h => hy ((mem_pts_iff hB).2 (Or.inr (mem_nodalPts_sigma.2 h)))⟩
  have hfl : ∀ y : (NodedSurface.sigma X).S, ∀ᶠ z in 𝓝 y, B.floor z = B.floor y := fun y => hB.isShape.floor_const.eventually_eq y
  refine exists_core_tendsto 𝓕.𝔅 hB hℓ (l := (𝒰 : Filter ℕ)) (w := R.readS Ψ) (w₀ := fun y => (B.a y, Ψ (B.u y))) (fun y hy => ?_) (fun y hy => ?_) fun y hy => ?_
  · obtain ⟨c, q⟩ := y
    obtain ⟨h1, h2⟩ := hp _ hy
    have h3 := (R.eventually_cylHol (J := J) h𝒰 hBn hh h2 h1).and (eventually_snd (l := (𝒰 : Filter ℕ)) ((continuous_piece (X := X) c).continuousAt.eventually (eventually_eventually_nhds.2 (hfl ⟨c, q⟩))))
    have h4 : Tendsto (fun x : ℕ × (X c).S => (x.1, inc X c x.2)) ((𝒰 : Filter ℕ) ×ˢ 𝓝 q) ((𝒰 : Filter ℕ) ×ˢ 𝓝 (inc X c q)) := tendsto_id.prodMap (continuous_piece c).continuousAt
    have h5 : 𝓝 (inc X c q) = map (inc X c) (𝓝 q) := (Topology.IsOpenEmbedding.map_nhds_eq (IsOpenEmbedding.sigmaMk (σ := fun c => (X c).S) (i := c)) q).symm
    change ∀ᶠ p in (𝒰 : Filter ℕ) ×ˢ 𝓝 (inc X c q), _
    rw [h5, ← Filter.map_id (f := (𝒰 : Filter ℕ)), Filter.prod_map_map_eq, eventually_map]
    filter_upwards [h3] with ⟨n, z⟩ ⟨a1, a2⟩
    refine (contMDiffAt_sigma_iff (M := fun c => (X c).S)).2 ?_
    have b1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × V) ∞ (fun z : (X c).S => ((Bn n).a (inc (Z n) c (R.pt n c z)) - Λ.s (B.floor (inc X c q)) n, Ψ ((Bn n).u (inc (Z n) c (R.pt n c z))))) z := by
      exact (a1.smooth_a.sub contMDiffAt_const).prodMk_space (hΨ.contMDiffAt.comp z a1.smooth_u)
    refine b1.congr_of_eventuallyEq ?_
    filter_upwards [(continuous_piece (X := X) c).continuousAt.eventually a2] with z' hz'
    change ((Bn n).a (inc (Z n) c (R.pt n c z')) - Λ.s (B.floor (inc X c z')) n, _) = _
    rw [hz']; rfl
  · obtain ⟨c, q⟩ := y
    obtain ⟨h1, h2⟩ := hp _ hy
    have h3 := hB.cylHol J hh₀ h1 fun h => h2 (mem_nodalPts_sigma.1 h)
    exact h3.smooth_a.prodMk_space (hΨ.contMDiffAt.comp _ h3.smooth_u)
  · obtain ⟨c, q⟩ := y
    obtain ⟨h1, h2⟩ := hp _ hy
    obtain ⟨h3, h4⟩ := R.smoothConv (J := J) h𝒰 hB hBn hh₀ hh h2 h1
    have h5 := smoothConvAt_prodMk h3 (SmoothConvAt.comp (f₂ := fun _ => Ψ) (g₂ := Ψ) (smoothConvAt_const (Eventually.of_forall fun q => hΨ q)) h4)
    refine smoothConvAt_sigma (h5.congr ?_ (Eventually.of_forall fun _ => rfl))
    filter_upwards [eventually_snd (l := (𝒰 : Filter ℕ)) ((continuous_piece (X := X) c).continuousAt.eventually (hfl ⟨c, q⟩))] with ⟨n, z⟩ hz
    change ((Bn n).a (inc (Z n) c (R.pt n c z)) - Λ.s (B.floor (inc X c z)) n, _) = _
    rw [hz]; rfl

end DomRep

end SFT
