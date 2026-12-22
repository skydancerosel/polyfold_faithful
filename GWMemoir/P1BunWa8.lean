import GWMemoir.P1BunWa7

/-!
# The forms of a chart at `D₁₂₃` in the one-node normal form

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52), §3.1 (pp. 63–70) and Lemma 3.17 (pp. 72–74). The object of `T_j` at `((κ, a), ξ)` is
the one-node object of the section `η` of the point with the parameter `a` and the ghost marks
`p1tcMT λ (κ_j + κ)`.

* **`p1bwt_T_out`**: a form represented by the vector `v` of the fibre of `T_j` is represented by
  `v` in the one-node normal form;
* **`p1bwt_T_int`**: the converse.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff glLength stdCutoff isCutoff_stdCutoff)

noncomputable section

namespace GWMemoir

local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

section T

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (TF : P1GBTFit D) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) {j : Fin nT}
  (hrT : D.rT j ≤ p1bwTRad TF) {x : (p1gbΨ D In h322 (.T j)).O}

/-- The ghost marks of the object of `T_j` at `x`. -/
abbrev p1bwtWT (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
    (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (j : Fin nT)
    (x : (p1gbΨ D In h322 (.T j)).O) : Fin 3 → ℂ :=
  p1tcMT (D.lT j) (D.κT j + x.down.1.1.1)

/-- The marks of the object over `a = 0`. -/
lemma p1bwt_marksT {l κ : ℂ} (h : P1TripLam l κ) (i : Fin 3) :
    p1TripMarked l κ (p1TripLab i) = (Sum.inr (p1ttU (p1tcMT l κ i)) : S2 ⊕ S2) := by
  obtain ⟨m0, m1, m2⟩ := p1tcMT_U (p1tco_lam_ne_zero h) h.1
  fin_cases i
  · exact congrArg Sum.inr m0.symm
  · exact congrArg Sum.inr m1.symm
  · exact congrArg Sum.inr m2.symm

/-- The map of the object over `a = 0`. -/
lemma p1bwt_uT0 (y : S2 ⊕ S2) : (p1bx24Ob0 In h322 x).u y =
    p1Mob (D.cT j) (p1bxPre (ntKEta D.CT x.down.1.2) y) := by
  have h : p1NEta (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono (p1nb_dense D.CT)
      (p1bvTX In h322 j x).1.2 = ntKEta D.CT x.down.1.2 := p1bw_kEta D.CT D.hle x.down.1.2
  rw [← h]; rfl

/-- `Θ_T(e_i) = I_c(m_i)`. -/
lemma p1bwt_Th_marks (ha0 : p1bvTa In h322 j x ≠ 0) (i : Fin 3) :
    p1bvTΘ In h322 j x (pt i) =
      p1ng1Inv (nodeSa_c (p1bvTa In h322 j x)) (p1ttU (p1bwtWT D In h322 j x i)) := by
  have ha := p1bwT_half In h322 j x
  have hl := p1tuLam (D.hΛT j) (p1t1In x.down)
  have h1 : p1bvTΘ In h322 j x (pt i) = p1Pt (p1tstV _ _ _ ha0 ha hl) i :=
    (p1tst_theta_eq ha0 ha hl (pt i)).symm.trans (p1Mob_eval _ i)
  rw [h1, p1tstV_eq, p1tc1_inv_U]
  congr 1
  fin_cases i
  · change _ / _ = _ * (1 / _); rw [mul_one_div]
  · change (0 : ℂ) = _ * 0; rw [mul_zero]
  · change _ / _ = _ * (1 / _); rw [mul_one_div]; rfl

/-- The normal form of the object over `a ≠ 0`. -/
lemma p1bwt_isoT (ha0 : p1bvTa In h322 j x ≠ 0) :
    ∃ (hQ : Injective fun i => p1ng1Inv (nodeSa_c (p1bvTa In h322 j x))
        (p1ttU (p1bwtWT D In h322 j x i)))
      (φ : (p1bz7Ob D (.T j) x).dom.Iso sphere3)
      (f : (p1nmSph _ hQ).Iso (p1bz7Ob D (.T j) x).dom),
      (∀ y : S2, (p1bz7Ob D (.T j) x).u (f.φ y) = p1Mob (D.cT j) (p1NGl stdCutoff
        (p1bvTa In h322 j x) (p1bxPre (ntKEta D.CT x.down.1.2)) y)) ∧
      ∀ ζ : Form E2 (p1bz7Ob D (.T j) x).dom, (f.pullbackForm ζ : Form E2 sphere3) =
        zwPull (p1bvTΘ In h322 j x).symm (φ.symm.pullbackForm ζ) := by
  have hm := p1bwt_Th_marks In h322 ha0
  have hQ : Injective fun i => p1ng1Inv (nodeSa_c (p1bvTa In h322 j x))
      (p1ttU (p1bwtWT D In h322 j x i)) := fun i i' e =>
    pt_injective ((p1bvTΘ In h322 j x).injective ((hm i).trans (e.trans (hm i').symm)))
  obtain ⟨φ⟩ := p1bvg_dom_T In h322 ha0
  let N : (p1nmSph _ hQ).Iso sphere3 := ⟨(p1bvTΘ In h322 j x).symm,
    zr_holo_symm (X := sphere3) (N := p1bvTΘ In h322 j x) (p1bvg_hol_T In h322 ha0),
    fun i => by
      have h := congrArg (p1bvTΘ In h322 j x).symm (hm i)
      rw [(p1bvTΘ In h322 j x).symm_apply_apply] at h
      exact h.symm, Set.image_empty _⟩
  refine ⟨hQ, φ, N.trans φ.symm, fun y => ?_, fun ζ => NodalSurface.Iso.pullbackForm_trans _ _ _⟩
  refine (p1bx24_u In h322 ha0 φ ((p1bvTΘ In h322 j x).symm y)).trans ?_
  change (p1MobAut (D.cT j)).φ (p1bu1G _ _ ((t4kM _).symm (t4kM _ (p1bvTΘ In h322 j x
    ((p1bvTΘ In h322 j x).symm y))))) = _
  rw [(t4kM _).symm_apply_apply, (p1bvTΘ In h322 j x).apply_symm_apply]
  rfl

/-- `M_a⁻¹` and `Θ⁻¹` undo `M_a ∘ Θ`. -/
lemma p1bwt_pullT (ζ : Form E2 sphere3) : zwPull (t4kM (p1bvTa In h322 j x)).symm
    (zwPull (p1bvTΘ In h322 j x).symm (zwPull (p1bx24Mh In h322 x) ζ)) = ζ := by
  have e : zwPull (p1bx24Mh In h322 x) ζ =
      zwPull (p1bvTΘ In h322 j x) (zwPull (t4kM (p1bvTa In h322 j x)) ζ) := zwPull_trans _ _ _
  rw [e, p1bu1_pull_symm_pull, p1bu1_pull_symm_pull]

variable {v : (p1bcTB TF In h322 j).rep.L x} {ζ : Form E2 (p1bz7Ob D (.T j) x).dom}

/-- **The forms of `T_j`** in the one-node normal form. -/
theorem p1bwt_T_out (hv : (p1bz13T TF In h322 j hrT x).Rep v ζ) :
    P1bwtOut D.CT (D.cT j) (p1bvTa In h322 j x) (ntKEta D.CT x.down.1.2) (p1bwtWT D In h322 j x)
      (p1bz7Ob D (.T j) x) v.1.down ζ := by
  by_cases ha0 : p1bvTa In h322 j x = 0
  · obtain ⟨f₀, ζ₀, h1, h2, e⟩ := p1bx24_out0 TF In h322 hrT ha0 hv
      (StableMap.Iso.refl (p1bz7Ob D (.T j) x))
    have hrefl : (StableMap.Iso.refl (p1bz7Ob D (.T j) x)).symm.φ.pullbackForm ζ = ζ :=
      NodalSurface.Iso.pullbackForm_of_eq_id _ (fun _ => rfl) ζ
    exact p1bwt_out_two p1TripLab (p1bwt_marksT (p1tuLam (D.hΛT j) (p1t1In x.down)))
      (p1bwt_uT0 In h322) ha0 f₀ (hrefl.symm.trans e) ⟨h1, h2⟩
  · refine ⟨fun h => absurd h ha0, fun _ => ?_⟩
    obtain ⟨hQ, φ, f, hf, hp⟩ := p1bwt_isoT In h322 ha0
    obtain ⟨ζ₀, h, e⟩ := p1bx24_out TF In h322 hrT ha0 φ hv
    refine ⟨hQ, f, hf, ?_⟩
    have e1 : zwPull (t4kM (p1bvTa In h322 j x)).symm (f.pullbackForm ζ) = ζ₀ := by
      rw [hp, e]; exact p1bwt_pullT In h322 ζ₀
    exact (congrArg (P1bwtAtN D.CT (D.cT j) (p1bvTa In h322 j x) _ v.1.down) e1).mpr
      ⟨h.1, fun _ => h.2⟩

/-- **The converse.** -/
theorem p1bwt_T_int (hI : P1bwtInt D.CT (D.cT j) (p1bvTa In h322 j x) (ntKEta D.CT x.down.1.2)
    (p1bwtWT D In h322 j x) (p1bz7Ob D (.T j) x) v.1.down ζ) :
    (p1bz13T TF In h322 j hrT x).Rep v ζ := by
  by_cases ha0 : p1bvTa In h322 j x = 0
  · have hrefl : (StableMap.Iso.refl (p1bz7Ob D (.T j) x)).symm.φ.pullbackForm ζ = ζ :=
      NodalSurface.Iso.pullbackForm_of_eq_id _ (fun _ => rfl) ζ
    refine (congrArg _ hrefl).mp (p1bx24_into0 TF In h322 hrT ha0 (fun f₀ ζ₀ e => ?_)
      (StableMap.Iso.refl (p1bz7Ob D (.T j) x)))
    subst e
    exact p1bwt_int_two p1TripLab (p1bwt_marksT (p1tuLam (D.hΛT j) (p1t1In x.down)))
      (p1bwt_uT0 In h322) ha0 f₀ hI
  · obtain ⟨hQ, φ, f, hf, hp⟩ := p1bwt_isoT In h322 ha0
    have hA := hI.ne ha0 hQ f hf
    set ζ₀ : Form E2 sphere3 :=
      zwPull (t4kM (p1bvTa In h322 j x)).symm (f.pullbackForm ζ) with hζ₀
    have e₀ : (φ.symm.pullbackForm ζ : Form E2 sphere3) = zwPull (p1bx24Mh In h322 x) ζ₀ := by
      have e : zwPull (p1bx24Mh In h322 x) ζ₀ =
          zwPull (p1bvTΘ In h322 j x) (zwPull (t4kM (p1bvTa In h322 j x)) ζ₀) :=
        zwPull_trans _ _ _
      have e2 : zwPull (t4kM (p1bvTa In h322 j x)) ζ₀ = f.pullbackForm ζ :=
        p1bu1_pull_symm_pull (t4kM (p1bvTa In h322 j x)).symm _
      rw [e, e2, hp]
      exact (p1bu1_pull_symm_pull (p1bvTΘ In h322 j x).symm _).symm
    exact p1bx24_into TF In h322 hrT ha0 φ e₀ ⟨hA.1, hA.2 (p1bvg_mem_T In h322 ha0)⟩

end T

end GWMemoir
