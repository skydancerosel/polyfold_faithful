import SFT.Building.FilledCoreLocal

/-!
# The filled section on the levels, in the variables of the estimate

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

* `srcM m b x`: the change of variables `srcB` on the level `m`; `toBase_srcM`.
* `filM Φ f m`: the filled section `f` on the level `m`, as a map of `(r, a)` and `((n, v), x)`; **`eventually_filM`**: near the centre its values are those of `f`.
* **`IsReadSection.coreLocalAt_filM_off`**: `CoreLocalAt` for `filM Φ f m` near every point which is in none of the closed discs.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck
open SFT.Fredholm (Ambient tanMap Contracts)

noncomputable section

namespace SFT.Filler

open SFT BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord
attribute [local instance] fintypeFreeX

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {C : SecCoord X 𝒜 h}

variable (𝒜 h) in
/-- **The change of variables on the level `m`.** -/
def srcM (Φ : ScOperator (SecSp 𝒜 h) (kerSp X 𝒜 h)) (m : ℕ) (b : KPar X) (x : (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m) : (KSrc X 𝒜 h) m :=
  ((b.1.1, b.1.2, Φ m (mkM 𝒜 h m (ZSp.par X.v₀ + x.1.1, x.2))), x.1.2)

variable {Φ : ScOperator (SecSp 𝒜 h) (kerSp X 𝒜 h)}

theorem toBase_srcM (m : ℕ) (b : KPar X) (x : (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m) : (KSrc X 𝒜 h).toBase m (srcM 𝒜 h Φ m b x) = srcB 𝒜 h Φ m b x := by
  have h1 : (SecSp 𝒜 h).toBase m (mkM 𝒜 h m (ZSp.par X.v₀, 0)) = SecSp.cen 𝒜 h X.v₀ :=
    (ScBanach.prod_toBase _ _ m _).trans (Prod.ext (ScBanach.const_toBase _ m _) (map_zero _))
  have h2 : (kerSp X 𝒜 h).toBase m (Φ m (mkM 𝒜 h m (ZSp.par X.v₀ + x.1.1, x.2))) = Φ 0 (SecSp.cen 𝒜 h X.v₀ + (SecSp 𝒜 h).toBase m (mkM 𝒜 h m (x.1.1, x.2))) := by
    rw [ScOperator.toBase_comm, ← h1, ← map_add, ← map_add]
    exact congrArg (fun w => Φ 0 ((SecSp 𝒜 h).toBase m (mkM 𝒜 h m w))) (Prod.ext rfl (zero_add _).symm)
  refine (ScBanach.prod_toBase _ _ m _).trans (Prod.ext ((ScBanach.prod_toBase _ _ m _).trans (Prod.ext (ScBanach.const_toBase _ m _) ((ScBanach.prod_toBase _ _ m _).trans (Prod.ext (ScBanach.const_toBase _ m _) h2)))) (ScBanach.const_toBase _ m _))

/-- **The filled section on the level `m`**, in the variables `(r, a)`, `((n, v), x)`. -/
def filM (Φ : ScOperator (SecSp 𝒜 h) (kerSp X 𝒜 h)) (f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0) (m : ℕ) (b : KPar X) (x : (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m) : ((mapBundle 𝒜 h).sp 2 le_rfl) m :=
  levelMap (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) f m (srcM 𝒜 h Φ m b x)

/-- **Near the centre the values are those of `f`.** -/
theorem eventually_filM {Fc : FibreChange C} {D : X.CRData} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc X 𝒜 h) 0)} {s₂ : ℝ} (hf : IsReadSection Fc D f W s₂) (hΦ : ∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k) (m : ℕ) :
    ∃ ε > 0, ∀ᶠ b in 𝓝 (kPar₀ X), ∀ x : (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m, ‖x‖ < ε → ∀ z, (mapBundle 𝒜 h).ev le_rfl m z (filM Φ f m b x) = evM 𝒜 h z (f (srcB 𝒜 h Φ m b x)) := by
  have h1 := (tendsto_srcB C hΦ m).eventually (inter_mem (mem_nhdsWithin_of_mem_nhds (hf.isOpen.mem_nhds hf.cen_mem)) self_mem_nhdsWithin)
  rw [nhds_prod_eq, eventually_prod_iff] at h1
  obtain ⟨pa, ha, pb, hb, hab⟩ := h1
  obtain ⟨ε, hε, hb'⟩ := Metric.eventually_nhds_iff.1 hb
  refine ⟨ε, hε, ?_⟩
  filter_upwards [ha] with b b1 x hx z
  have h2 : srcB 𝒜 h Φ m b x ∈ W ∩ kquad X 𝒜 h := hab b1 (hb' (by rw [dist_zero_right]; exact hx))
  have h3 : srcM 𝒜 h Φ m b x ∈ (KSrc X 𝒜 h).lvlSet (W ∩ kquad X 𝒜 h) m := by
    change (KSrc X 𝒜 h).toBase m (srcM 𝒜 h Φ m b x) ∈ W ∩ kquad X 𝒜 h
    rw [toBase_srcM]; exact h2
  have h4 : ((mapBundle 𝒜 h).sp 2 le_rfl).toBase m (filM Φ f m b x) = f (srcB 𝒜 h Φ m b x) := by
    rw [← toBase_srcM]; exact (hf.smooth 1).isSc0.toBase_levelMap h3
  rw [← h4, EndBundle.ev_base]

/-- **The estimate for the filled section on the level `m` off the discs.** -/
theorem IsReadSection.coreLocalAt_filM_off {Fc : FibreChange C} {D : X.CRData} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc X 𝒜 h) 0)} {s₂ : ℝ} (hf : IsReadSection Fc D f W s₂) (hΦ : ∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k) (m : ℕ)
    {y : X.Srf.S} (hy : y ∈ offDiscs X) : CoreLocalAt (mapBundle 𝒜 h) le_rfl m (kPar₀ X) (filM Φ f m) y := hf.coreLocalAt_off hΦ (eventually_filM hf hΦ m) hy

end SFT.Filler
