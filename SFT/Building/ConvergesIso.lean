import SFT.Building.ConvergesHolomorphic
import SFT.Building.FamilyConverge

/-!
# The buildings `B_n` as glued data

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, Geom. Topol. 7 (2003), 7.2, 7.3 and 10.2, Step 4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*
(arXiv 1808.07147), Section 13.1 and Definition 11.2.

`DomRep Λ 𝓕` gives the domains of the `B_n` as members of a family. Here the whole data of `B_n`, that is the floors, the punctures and marked points, the orbits and the angles, are compared with the data
glued from `B`.

* `DomRep.exists_iso`: the isomorphisms of the glued surfaces with the domains of the `B_n`, with their derivatives.
* `GeometricLim.par`: **the parameters `r_m(n)` of the interfaces**: `φ(r_m) = s_{m+1}(n) - s_m(n)` if the floors `m`, `m + 1` of `B` are parts of one floor of `B_n`, and `r_m = 0` otherwise. They tend to `0`, and
  `floorIndex_par`: the floor `j` of `B` becomes the floor `g j`.
* **`DomRep.exists_glueIso`**: with these `r(n)`, and with angles at the interfaces which are not glued given by the directions of `AngleLim`, the glued data are isomorphic to `B_n`; the map is the one of `B_n`,
  shifted on every floor.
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
  {H : StableHamiltonian E Q n} {ι : Type} {𝒰 : Ultrafilter ι} {I : Type} [Fintype I] {X : I → NodalSurface 0} {𝒟 : ∀ c, SmallDiskStructure (X c)}
  {Z : ι → I → NodalSurface 0} {k : ℕ} {δ₀ : OrbitsStar H → ℝ} {B : BuildingData H (NodedSurface.sigma X)}
  {Φ : ∀ c, Degeneration 𝒰 (𝒟 c) fun n => Z n c} {Bn : ∀ n, BuildingData H (NodedSurface.sigma (Z n))} {P F₀ : Set (NodedSurface.sigma X).S}

/-! ## 1. The parameters of the interfaces -/

namespace GeometricLim

variable (Λ : GeometricLim Φ B Bn)

open Classical in
/-- **The parameters of the interfaces**: `φ(r_m) = s_{m+1} - s_m` if the interface is glued in `B_n`, and `r_m = 0` if not. -/
def par (i : ι) (m : Fin B.top) : ℝ := if Λ.g (m + 1) = Λ.g m then (Real.log (Real.exp 1 + (Λ.s (m + 1) i - Λ.s m i)))⁻¹ else 0

theorem eventually_par : ∀ᶠ i in 𝒰, ∀ m, 0 ≤ Λ.par i m ∧ (Λ.par i m = 0 ↔ Λ.g (m + 1) ≠ Λ.g m) ∧ (Λ.par i m ≠ 0 → expProfile (Λ.par i m) = Λ.s (m + 1) i - Λ.s m i) := by
  refine eventually_all.2 fun m => ?_
  by_cases h : Λ.g (m + 1) = Λ.g m
  · filter_upwards [(Λ.s_succ m m.2 h).eventually (eventually_gt_atTop 0)] with i hi
    have h1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.2 one_pos
    have h2 : 0 < Real.log (Real.exp 1 + (Λ.s (m + 1) i - Λ.s m i)) := Real.log_pos (by linarith)
    have e : Λ.par i m = (Real.log (Real.exp 1 + (Λ.s (m + 1) i - Λ.s m i)))⁻¹ := if_pos h
    refine ⟨e ▸ (inv_pos.2 h2).le, iff_of_false (e ▸ (inv_pos.2 h2).ne') (not_not.2 h), fun _ => ?_⟩
    rw [e, expProfile, inv_inv, Real.exp_log (by linarith), add_sub_cancel_left]
  · have e : ∀ i, Λ.par i m = 0 := fun i => if_neg h
    exact Eventually.of_forall fun i => ⟨(e i).ge, iff_of_true (e i) h, fun h' => absurd (e i) h'⟩

/-- **The parameters tend to `0`.** -/
theorem tendsto_par : Tendsto Λ.par 𝒰 (𝓝 0) := by
  refine tendsto_pi_nhds.2 fun m => ?_
  by_cases h : Λ.g (m + 1) = Λ.g m
  · have h1 := (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ (Real.exp 1) (Λ.s_succ m m.2 h))))
    exact h1.congr fun i => (if_pos h).symm
  · exact tendsto_const_nhds.congr fun i => (if_neg h).symm

/-- **The floors**: `floorIndex r j = g j`. -/
theorem floorIndex_eq {r : Fin B.top → ℝ} (h : ∀ m, r m = 0 ↔ Λ.g (m + 1) ≠ Λ.g m) : ∀ j ≤ B.top, floorIndex r j = Λ.g j := by
  intro j
  induction j with
  | zero => exact fun _ => (floorIndex_zero r).trans Λ.g_zero.symm
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    by_cases h2 : Λ.g (j + 1) = Λ.g j
    · exact (floorIndex_succ_of_ne (m := ⟨j, hj⟩) fun h3 => (h ⟨j, hj⟩).1 h3 h2).trans (h1.trans h2.symm)
    · exact ((floorIndex_succ_of_eq (m := ⟨j, hj⟩) ((h ⟨j, hj⟩).2 h2)).trans (by rw [h1])).trans ((Λ.g_succ j hj).resolve_left h2).symm

/-- Floors of `B` which are parts of one floor of `B_n` have shifts with `gluedShift r j - s_j` independent of `j`. -/
theorem gluedShift_sub {i : ι} {r : Fin B.top → ℝ} (h : ∀ m, r m = 0 ↔ Λ.g (m + 1) ≠ Λ.g m) (h' : ∀ m, r m ≠ 0 → expProfile (r m) = Λ.s (m + 1) i - Λ.s m i) :
    ∀ j l : Fin (B.top + 1), Λ.g j = Λ.g l → gluedShift r j - Λ.s j i = gluedShift r l - Λ.s l i := by
  have key : ∀ (d : ℕ) (j l : Fin (B.top + 1)), (l : ℕ) = j + d → Λ.g j = Λ.g l → gluedShift r j - Λ.s j i = gluedShift r l - Λ.s l i := by
    intro d
    induction d with
    | zero => exact fun j l hl _ => by rw [show j = l from Fin.ext hl.symm]
    | succ d ih =>
      intro j l hl hg
      have h1 : (j : ℕ) + d < B.top := by have := l.2; omega
      let m : Fin B.top := ⟨j + d, h1⟩
      obtain rfl : l = m.succ := Fin.ext (by simp only [Fin.val_succ, m]; omega)
      have mono := floorIndex_mono r
      have e1 := Λ.floorIndex_eq h j (by omega)
      have e2 := Λ.floorIndex_eq h (j + d) (by omega)
      have e3 := Λ.floorIndex_eq h (j + d + 1) (by omega)
      have hg' : Λ.g j = Λ.g (j + d + 1) := hg
      have a1 := mono (show (j : ℕ) ≤ j + d by omega)
      have a2 := mono (show (j : ℕ) + d ≤ j + d + 1 by omega)
      have h2 : Λ.g j = Λ.g (j + d) := by omega
      have h3 : r m ≠ 0 := fun h4 => (h m).1 h4 (show Λ.g (j + d + 1) = Λ.g (j + d) by omega)
      have h5 := ih j m.castSucc rfl h2
      have h6 := (gluedShift_succ (r := r) m).2 h3
      have h7 := h' m h3
      rw [h5, h6, h7]
      change _ - Λ.s m i = _ - Λ.s (m + 1) i
      ring
  intro j l hg
  rcases le_total (j : ℕ) l with hl | hl
  · exact key (l - j) j l (by omega) hg
  · exact (key (j - l) l j (by omega) hg.symm).symm

end GeometricLim

/-! ## 2. The isomorphisms of the domains -/

namespace DomRep

variable {Λ : GeometricLim Φ B Bn} {𝓕 : BuildingFamily B P F₀} (R : DomRep Λ 𝓕)

/-- **The isomorphisms of the glued surfaces with the domains of the `B_n`.** -/
theorem exists_iso : ∀ᶠ i in 𝒰, ∀ (m : MultiPar X) (kk : ∀ c, AlmostComplexStructure E2 (X c).S) (hk : ∀ c, (𝓕.𝔅.𝒟 c).AgreesOn (kk c)), m = R.cc i → (kk = fun c => (𝓕.S.G c).𝔡.j (R.v i c)) →
    ∃ e : (MultiDisks.glued 𝓕.𝔅.𝒟 m hk).Iso (NodedSurface.sigma (Z i)), ∀ c q, e.φ (MultiDisks.proj 𝓕.𝔅.𝒟 m hk ⟨c, q⟩) = inc (Z i) c (R.pt i c q) ∧
      (q ∈ (𝓕.𝔅.𝒟 c).dom (m c) → ∀ v : E2, e.D (MultiDisks.proj 𝓕.𝔅.𝒟 m hk ⟨c, q⟩) (MultiDisks.D 𝓕.𝔅.𝒟 m hk ⟨c, q⟩ v) =
        mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (R.ψ i c) ((𝓕.𝔅.𝒟 c).proj (R.cc i c) q) (((𝓕.𝔅.𝒟 c).plumb (R.cc i c)).dproj q v)) := by
  filter_upwards [eventually_all.2 fun c => (R.rep c).iso] with i h m kk hk hm hkk
  subst hm hkk
  choose hk' e he using h
  let f : (MultiDisks.glued 𝓕.𝔅.𝒟 (R.cc i) hk).Iso (NodedSurface.sigma (Z i)) := NodedSurface.sigmaIso (Equiv.refl I) e
  have h1 : ∀ c p, f.φ ⟨c, p⟩ = inc (Z i) c ((e c).φ p) := fun c p => rfl
  refine ⟨f, fun c q => ⟨(h1 c _).trans (congrArg (inc (Z i) c) (he c _)), fun hq v => ?_⟩⟩
  have hψ : R.ψ i c = (e c).φ := funext fun p => (he c p).symm
  rw [MultiDisks.D_mk hk hq, hψ]
  have h2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (e c).φ ((𝓕.𝔅.𝒟 c).proj (R.cc i c) q) := ((e c).φ.contMDiff _).mdifferentiableAt (by simp)
  have h3 := (contMDiff_sigmaMk (M := fun c => (Z i c).S) (J₀ := 𝓘(ℝ, E2)) (n := ∞) c ((e c).φ ((𝓕.𝔅.𝒟 c).proj (R.cc i c) q))).mdifferentiableAt (by simp)
  have h4 : (f.D (MultiDisks.proj 𝓕.𝔅.𝒟 (R.cc i) hk ⟨c, q⟩) : E2 →L[ℝ] E2) = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (e c).φ ((𝓕.𝔅.𝒟 c).proj (R.cc i c) q) := by
    refine (mfderiv_sigma (M := fun c => (𝓕.𝔅.𝒟 c).Glued (R.cc i c)) (J₀ := 𝓘(ℝ, E2)) (J₁ := 𝓘(ℝ, E2)) f.φ c _).trans ?_
    refine (mfderiv_comp _ h3 h2).trans (ContinuousLinearMap.ext fun v => ?_)
    exact congrArg (fun T : E2 →L[ℝ] E2 => T ((show E2 →L[ℝ] E2 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (e c).φ ((𝓕.𝔅.𝒟 c).proj (R.cc i c) q)) v))
      (mfderiv_sigmaMk (M := fun c => (Z i c).S) (J₀ := 𝓘(ℝ, E2)) c ((e c).φ ((𝓕.𝔅.𝒟 c).proj (R.cc i c) q)))
  exact congrArg (fun T : E2 →L[ℝ] E2 => T (((𝓕.𝔅.𝒟 c).plumb (R.cc i c)).dproj q v)) h4

/-- **The periodic orbits** at the punctures which are not glued. -/
theorem eventually_orbit (hB : B.IsShape) : ∀ᶠ i in 𝒰, ∀ z ∈ B.punct, z ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (R.cc i) → inc (Z i) z.1 (R.pt i z.1 z.2) ∈ (Bn i).punct →
    (Bn i).orbit (inc (Z i) z.1 (R.pt i z.1 z.2)) = B.orbit z := by
  have hf : B.punct.Finite := hB.finite_punct
  refine (eventually_all_finite hf).2 fun z hz => ?_
  by_cases h : ∀ᶠ i in 𝒰, z ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (R.cc i) ∧ inc (Z i) z.1 (R.pt i z.1 z.2) ∈ (Bn i).punct
  swap
  · exact (Ultrafilter.eventually_not.2 h).mono fun i a b c => absurd ⟨b, c⟩ a
  have hd : ∀ᶠ i in 𝒰, z.2 ∈ (𝓕.𝔅.𝒟 z.1).dom (R.cc i z.1) := h.mono fun i a => a.1
  have h1 : Near (Φ z.1) (fun i => R.pt i z.1 z.2) z.2 := R.near tendsto_const_nhds hd fun y hy => by
    refine tendsto_const_nhds.congr' (hd.mono fun i a => ?_)
    have h2 : (R.cc i).at' z = 0 := (MultiDisks.nodal_mem_dom_iff (𝒟 := 𝓕.𝔅.𝒟) (a := R.cc i) (mem_nodalPts_sigma.2 (hy ▸ y.2))).1 a
    have h3 : (R.cc i z.1).at' y = 0 := by
      have h4 := (R.cc i).at_mk y
      rw [← hy] at h4
      exact h4.symm.trans h2
    exact ((congrArg (· / (𝓕.𝔅.𝒟 z.1).chart y z.2) h3).trans (zero_div _)).symm
  exact (Λ.punct_near z.1 _ z.2 h1 (h.mono fun i a => a.2)).2.2.mono fun i a _ _ => a

/-! ## 3. The comparison of the data -/

/-- **The `B_n` are glued data.** For the `r_m` with `φ(r_m) = s_{m+1} - s_m`, the parameters `c_n` of the necks, and angles `𝒜` which at the interfaces with `c_n = 0` are the ones with the directions `d_n`, the data
glued from `B` with the map of `B_n`, shifted on every floor, are isomorphic to `B_n`. The directions `d_n` converge to the direction of the angle of `B`, and `c_n = |c_n| d_n`. -/
theorem exists_glueIso (A : AngleLim Φ B Bn) (hB : B.IsShape) (hBn : ∀ i, (Bn i).IsBuilding k δ₀) (hk3 : 3 ≤ k) (hδ : ∀ o, 0 < δ₀ o) :
    ∃ (d : ∀ c, General.nodalPts (X c) → ι → ℂ) (d₀ : ∀ c, General.nodalPts (X c) → ℂ),
      (∀ c x, B.IsIface (inc X c x.1) (inc X c (partner x).1) → ‖d₀ c x‖ = 1 ∧ (∀ᶠ i in 𝒰, ‖d c x i‖ = 1) ∧ Tendsto (d c x) 𝒰 (𝓝 (d₀ c x)) ∧ (∀ᶠ i in 𝒰, (R.cc i c).at' x = ‖(R.cc i c).at' x‖ * d c x i) ∧
        ∀ w, w ∈ B.angle (inc X c x.1) (inc X c (partner x).1) ↔ ∃ r : ℝ, 0 < r ∧ dProd ((𝓕.𝔅.𝒟 c).chart x) ((𝓕.𝔅.𝒟 c).chart (partner x)) x.1 (partner x).1 w = r * d₀ c x) ∧
      ∀ᶠ i in 𝒰, ∀ (m : MultiPar X) (kk : ∀ c, AlmostComplexStructure E2 (X c).S) (hk : ∀ c, (𝓕.𝔅.𝒟 c).AgreesOn (kk c)), m = R.cc i → (kk = fun c => (𝓕.S.G c).𝔡.j (R.v i c)) →
        ∀ (r : Fin B.top → ℝ) (𝒜 : (NodedSurface.sigma X).S → (NodedSurface.sigma X).S → Set (E2 × E2)), ({ B with angle := 𝒜 } : BuildingData H (NodedSurface.sigma X)).IsShape →
          ({ B with angle := 𝒜 } : BuildingData H (NodedSurface.sigma X)).Admissible m r → (∀ l, r l = 0 ↔ Λ.g (l + 1) ≠ Λ.g l) → (∀ l, r l ≠ 0 → expProfile (r l) = Λ.s (l + 1) i - Λ.s l i) →
          (∀ c x, B.IsIface (inc X c x.1) (inc X c (partner x).1) → (m c).at' x = 0 → ∀ w, w ∈ 𝒜 (inc X c x.1) (inc X c (partner x).1) ↔
            ∃ r : ℝ, 0 < r ∧ dProd ((𝓕.𝔅.𝒟 c).chart x) ((𝓕.𝔅.𝒟 c).chart (partner x)) x.1 (partner x).1 w = r * d c x i) →
          ∃ (a' : (MultiDisks.glued 𝓕.𝔅.𝒟 m hk).S → ℝ) (u' : (MultiDisks.glued 𝓕.𝔅.𝒟 m hk).S → Q),
            (∃ hb : (({ B with angle := 𝒜 } : BuildingData H (NodedSurface.sigma X)).glue 𝓕.𝔅.𝒟 m r hk a' u').IsBuilding k δ₀,
              Nonempty (Building.Iso (⟨_, _, hb⟩ : Building H k δ₀) ⟨_, Bn i, hBn i⟩)) ∧
            ∀ y ∈ MultiDisks.dom 𝓕.𝔅.𝒟 m, a' (MultiDisks.proj 𝓕.𝔅.𝒟 m hk y) = (Bn i).a (inc (Z i) y.1 (R.pt i y.1 y.2)) - Λ.s (B.floor y) i + gluedShift r ⟨B.floor y, Nat.lt_succ_of_le (hB.floor_le y)⟩ ∧
              u' (MultiDisks.proj 𝓕.𝔅.𝒟 m hk y) = (Bn i).u (inc (Z i) y.1 (R.pt i y.1 y.2)) := by
  classical
  have hd : ∀ (c : I) (x : General.nodalPts (X c)), ∃ (d : ι → ℂ) (d₀ : ℂ), B.IsIface (inc X c x.1) (inc X c (partner x).1) → (‖d₀‖ = 1 ∧ (∀ᶠ i in 𝒰, ‖d i‖ = 1) ∧ Tendsto d 𝒰 (𝓝 d₀) ∧
      (∀ᶠ i in 𝒰, (R.cc i c).at' x = ‖(R.cc i c).at' x‖ * d i) ∧ (∀ w, w ∈ B.angle (inc X c x.1) (inc X c (partner x).1) ↔ ∃ r : ℝ, 0 < r ∧ dProd ((𝓕.𝔅.𝒟 c).chart x) ((𝓕.𝔅.𝒟 c).chart (partner x)) x.1 (partner x).1 w = r * d₀) ∧
      ∀ᶠ n in 𝒰, (R.cc n c).at' x = 0 → ∀ v : E2 × E2,
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (R.ψ n c) ((𝓕.𝔅.𝒟 c).proj (R.cc n c) x.1) (((𝓕.𝔅.𝒟 c).plumb (R.cc n c)).dproj x.1 v.1),
          mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (R.ψ n c) ((𝓕.𝔅.𝒟 c).proj (R.cc n c) (partner x).1) (((𝓕.𝔅.𝒟 c).plumb (R.cc n c)).dproj (partner x).1 v.2)) ∈
            (Bn n).angle (inc (Z n) c (R.pt n c x.1)) (inc (Z n) c (R.pt n c (partner x).1)) ↔
          ∃ r : ℝ, 0 < r ∧ dProd ((𝓕.𝔅.𝒟 c).chart x) ((𝓕.𝔅.𝒟 c).chart (partner x)) x.1 (partner x).1 v = r * d n) := fun c x => by
    by_cases h : B.IsIface (inc X c x.1) (inc X c (partner x).1)
    · obtain ⟨d, d₀, h⟩ := R.exists_dirs A h
      exact ⟨d, d₀, fun _ => h⟩
    · exact ⟨0, 0, fun h' => absurd h' h⟩
  choose d d₀ hd using hd
  refine ⟨d, d₀, fun c x h => ⟨(hd c x h).1, (hd c x h).2.1, (hd c x h).2.2.1, (hd c x h).2.2.2.1, (hd c x h).2.2.2.2.1⟩, ?_⟩
  have hfr : B.free.Finite := (hB.finite_neg.union hB.finite_mark).union hB.finite_pos
  have F3 : ∀ᶠ i in 𝒰, ∀ z ∈ B.free, R.pt i z.1 z.2 = Λ.tr i z.1 z.2 := (eventually_all_finite hfr).2 fun z hz => R.free z.1 z.2 hz
  have F6 := eventually_all.2 fun c => eventually_all.2 fun x : General.nodalPts (X c) => eventually_imp_distrib_left.2 fun h => (hd c x h).2.2.2.2.2
  filter_upwards [R.exists_iso, eventually_all.2 fun c => R.floor hB c, F3, Λ.g_top, R.eventually_orbit hB, F6] with i F1 F2 F3 F4 F5 F6 m kk hk hm hkk r 𝒜 hS hAd hr hr' hang
  obtain ⟨e, he⟩ := F1 m kk hk hm hkk
  subst hm
  set D : BuildingData H (NodedSurface.sigma X) := { B with angle := 𝒜 } with hD
  have he1 : ∀ y, e.φ (MultiDisks.proj 𝓕.𝔅.𝒟 (R.cc i) hk y) = inc (Z i) y.1 (R.pt i y.1 y.2) := fun y => (he y.1 y.2).1
  have hcore : D.neg ∪ D.mark ∪ D.pos ⊆ MultiDisks.core 𝓕.𝔅.𝒟 (R.cc i) := 𝓕.𝔅.free_subset_core _
  -- the shifts of the floors of `B_n`
  let σ : ℕ → ℝ := fun l => if h : ∃ j : Fin (B.top + 1), Λ.g j = l then gluedShift r h.choose - Λ.s h.choose i else 0
  have hσ : ∀ j : Fin (B.top + 1), σ (Λ.g j) = gluedShift r j - Λ.s j i := fun j => by
    have h : ∃ j' : Fin (B.top + 1), Λ.g j' = Λ.g j := ⟨j, rfl⟩
    rw [show σ (Λ.g j) = _ from dif_pos h]
    exact Λ.gluedShift_sub hr hr' _ _ h.choose_spec
  let a' : (MultiDisks.glued 𝓕.𝔅.𝒟 (R.cc i) hk).S → ℝ := fun ζ => (Bn i).a (e.φ ζ) + σ ((Bn i).floor (e.φ ζ))
  let u' : (MultiDisks.glued 𝓕.𝔅.𝒟 (R.cc i) hk).S → Q := fun ζ => (Bn i).u (e.φ ζ)
  set G := D.glue 𝓕.𝔅.𝒟 (R.cc i) r hk a' u' with hG
  -- the points with labels
  have lab : ∀ (S : Set (NodedSurface.sigma X).S) (S' : Set (NodedSurface.sigma (Z i)).S), S ⊆ B.free → (∀ c y, inc (Z i) c y ∈ S' ↔ ∃ z, inc X c z ∈ S ∧ Λ.tr i c z = y) →
      MultiDisks.proj 𝓕.𝔅.𝒟 (R.cc i) hk '' S = e.φ ⁻¹' S' := fun S S' hS' h => by
    ext ζ
    obtain ⟨⟨c, q⟩, -, rfl⟩ := MultiDisks.exists_rep hk ζ
    refine Iff.trans ?_ ((h c _).symm.trans (iff_of_eq (congrArg (· ∈ S') (he1 ⟨c, q⟩))).symm)
    constructor
    · rintro ⟨⟨c', z⟩, hz, h1⟩
      obtain rfl : c' = c := congrArg Sigma.fst h1
      have h2 : inc (Z i) c' (R.pt i c' z) = inc (Z i) c' (R.pt i c' q) := (he1 ⟨c', z⟩).symm.trans ((congrArg e.φ h1).trans (he1 ⟨c', q⟩))
      exact ⟨z, hz, (F3 _ (hS' hz)).symm.trans (sigma_mk_injective (β := fun c => (Z i c).S) h2)⟩
    · rintro ⟨z, hz, h1⟩
      refine ⟨⟨c, z⟩, hz, e.injective ?_⟩
      exact (he1 ⟨c, z⟩).trans ((congrArg (inc (Z i) c) ((F3 _ (hS' hz)).trans h1)).trans (he1 ⟨c, q⟩).symm)
  have e1 : G.neg = ((Bn i).pull e).neg := lab _ _ (fun z hz => Or.inl (Or.inl hz)) (Λ.neg_iff i)
  have e2 : G.mark = ((Bn i).pull e).mark := lab _ _ (fun z hz => Or.inl (Or.inr hz)) (Λ.mark_iff i)
  have e3 : G.pos = ((Bn i).pull e).pos := lab _ _ (fun z hz => Or.inr hz) (Λ.pos_iff i)
  have hfl : ∀ j ≤ B.top, floorIndex r j = Λ.g j := Λ.floorIndex_eq hr
  have e4 : G.top = ((Bn i).pull e).top := (hfl _ le_rfl).trans F4.symm
  have e5' : ∀ y ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (R.cc i), (Bn i).floor (e.φ (MultiDisks.proj 𝓕.𝔅.𝒟 (R.cc i) hk y)) = Λ.g (B.floor y) := fun y hy => by
    rw [he1]; exact F2 y.1 y.2 hy
  have e5 : G.floor = ((Bn i).pull e).floor := funext fun ζ => by
    obtain ⟨y, hy, rfl⟩ := MultiDisks.exists_rep hk ζ
    exact ((hS.glue_floor hk hAd hy).trans (hfl _ (hB.floor_le y))).trans (e5' y hy).symm
  have eI : G.IsIface = ((Bn i).pull e).IsIface := by funext z z'; simp only [IsIface, e5]
  have eP : G.punct = ((Bn i).pull e).punct := by simp only [punct, posAll, negAll, eI, e1, e3]
  have e6 : G.orbit = ((Bn i).pull e).orbit := funext fun ζ => by
    obtain ⟨y, hy, rfl⟩ := MultiDisks.exists_rep hk ζ
    rw [show G.orbit (MultiDisks.proj 𝓕.𝔅.𝒟 (R.cc i) hk y) = B.orbit y from hS.glue_orbit hk hcore hy]
    change _ = (Bn i).orbit (e.φ _)
    have h1 : MultiDisks.proj 𝓕.𝔅.𝒟 (R.cc i) hk y ∈ G.punct ↔ y ∈ B.punct := hS.proj_mem_glue_punct hk hAd hcore hy
    rw [eP, punct_pull, mem_preimage] at h1
    by_cases h2 : y ∈ B.punct
    · have h3 := h1.2 h2
      rw [he1] at h3 ⊢
      exact (F5 y h2 hy h3).symm
    · rw [((hBn i).isShape.orbit_none _).2 fun h3 => h2 (h1.1 h3), (hB.orbit_none _).2 h2]
  have e7 : G.angle = ((Bn i).pull e).angle := by
    funext ζ ζ'
    by_cases h : G.IsIface ζ ζ'
    swap
    · have h1 : G.angle ζ ζ' = ∅ := eq_empty_of_forall_notMem fun w ⟨z, z', a1, a2, a3, a4, _⟩ => h ((hS.glue_isIface hk hAd).2 ⟨z, z', a1, a2, a3, a4⟩)
      rw [eI, isIface_pull] at h
      rw [h1]
      change _ = Prod.map (e.D ζ) (e.D ζ') ⁻¹' (Bn i).angle (e.φ ζ) (e.φ ζ')
      rw [(hBn i).isShape.angle_empty _ _ h, preimage_empty]
    obtain ⟨z, z', a1, a2, rfl, rfl⟩ := (hS.glue_isIface hk hAd).1 h
    obtain ⟨c, x, rfl, rfl⟩ := mem_nodes_sigma.1 a1.1
    have a2' : (R.cc i c).at' x = 0 := ((R.cc i).at_mk x).symm.trans a2
    have b1 := MultiDisks.core_subset_dom (mem_core_of_nodes (𝒟 := 𝓕.𝔅.𝒟) a1.1 a2).1
    have b2 := MultiDisks.core_subset_dom (mem_core_of_nodes (𝒟 := 𝓕.𝔅.𝒟) a1.1 a2).2
    have g1 := hang c x a1 a2'
    have g2 := F6 c x a1 a2'
    ext w
    have B1 := MultiDisks.D_bijective hk b1
    have B2 := MultiDisks.D_bijective hk b2
    obtain ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩ := And.intro (B1.2 w.1) (B2.2 w.2)
    have hw : w = Prod.map (MultiDisks.D 𝓕.𝔅.𝒟 (R.cc i) hk ⟨c, x.1⟩) (MultiDisks.D 𝓕.𝔅.𝒟 (R.cc i) hk ⟨c, (partner x).1⟩) (w₁, w₂) := Prod.ext hw₁.symm hw₂.symm
    have c1 : w ∈ ((Bn i).pull e).angle (MultiDisks.proj 𝓕.𝔅.𝒟 (R.cc i) hk ⟨c, x.1⟩) (MultiDisks.proj 𝓕.𝔅.𝒟 (R.cc i) hk ⟨c, (partner x).1⟩) ↔ (w₁, w₂) ∈ 𝒜 (inc X c x.1) (inc X c (partner x).1) := by
      rw [g1, ← g2, hw]
      change (e.D _ (MultiDisks.D 𝓕.𝔅.𝒟 (R.cc i) hk ⟨c, x.1⟩ w₁), e.D _ (MultiDisks.D 𝓕.𝔅.𝒟 (R.cc i) hk ⟨c, (partner x).1⟩ w₂)) ∈ (Bn i).angle (e.φ _) (e.φ _) ↔ _
      rw [(he c x.1).2 b1, (he c (partner x).1).2 b2]
      exact iff_of_eq (congrArg₂ (fun p q => _ ∈ (Bn i).angle p q) (he1 ⟨c, x.1⟩) (he1 ⟨c, (partner x).1⟩))
    rw [c1]
    constructor
    · rintro ⟨z, z', a1', a2'', a3, a4, v, hv, hv'⟩
      have h1 := MultiDisks.injOn_core hk (mem_core_of_nodes a1'.1 a2'').1 (mem_core_of_nodes a1.1 a2).1 a3
      have h2 := MultiDisks.injOn_core hk (mem_core_of_nodes a1'.1 a2'').2 (mem_core_of_nodes a1.1 a2).2 a4
      subst h1 h2
      have h3 : v = (w₁, w₂) := Prod.ext (B1.1 ((congrArg Prod.fst hv').trans hw₁.symm)) (B2.1 ((congrArg Prod.snd hv').trans hw₂.symm))
      exact h3 ▸ hv
    · exact fun h => ⟨_, _, a1, a2, rfl, rfl, _, h, hw.symm⟩
  have hGe : G = { (Bn i).pull e with a := a', u := u' } := by
    have : ∀ G' : BuildingData H (MultiDisks.glued 𝓕.𝔅.𝒟 (R.cc i) hk), G.neg = G'.neg → G.mark = G'.mark → G.pos = G'.pos → G.top = G'.top → G.floor = G'.floor → G.orbit = G'.orbit → G.a = G'.a → G.u = G'.u →
        G.angle = G'.angle → G = G' := fun G' h1 h2 h3 h4 h5 h6 h7 h8 h9 => by
      cases G'; simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9; subst h1 h2 h3 h4 h5 h6 h7 h8 h9; rfl
    exact this _ e1 e2 e3 e4 e5 e6 rfl rfl e7
  have hb0 := (hBn i).pull e hk3 hδ
  have hb : G.IsBuilding k δ₀ := by
    rw [hGe]
    exact hb0.congr_punct (fun o => (hδ o).le) σ (fun x _ => rfl) fun x _ => rfl
  refine ⟨a', u', ⟨hb, ⟨Building.Iso.ofRel (α := ⟨_, _, hb⟩) (β := ⟨_, Bn i, hBn i⟩) e ?_⟩⟩, fun y hy => ⟨?_, ?_⟩⟩
  · exact ⟨e1.symm, e2.symm, e3.symm, e5.symm, e7.symm, fun x _ => rfl, fun l => -σ l, fun x _ => by
      change (Bn i).a (e.φ x) = (Bn i).a (e.φ x) + σ ((Bn i).floor (e.φ x)) + -σ (G.floor x)
      rw [e5]
      exact (add_neg_cancel_right _ _).symm⟩
  · change (Bn i).a (e.φ _) + σ ((Bn i).floor (e.φ _)) = _
    rw [e5' y hy, he1, hσ ⟨B.floor y, Nat.lt_succ_of_le (hB.floor_le y)⟩]
    ring
  · change (Bn i).u (e.φ _) = _
    rw [he1]

end DomRep

end SFT
