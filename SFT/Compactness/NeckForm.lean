import SFT.Compactness.CylinderClass
import SFT.Compactness.LimitData
import SFT.Compactness.AreaCylinder
import SFT.Compactness.SmallArea
import SFT.Building.PubLim

/-!
# The forms of the maps at the nodal points and the marked points

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 5.5 to 5.7, 7.3 and 10.2.3.  On a neck, and near a puncture, a holomorphic map with small area is near one trivial cylinder or near one point.  The definitions and the proofs are ours.

The polar coordinates are `z = e^{-2π(s + it)}` on both sides of a neck `z w = c`; so `(s', t') = (R - s, ϑ - t)`, with `R = (1/2π) log(1/|c|)` and `c/|c| = e^{-2πiϑ}`.

* `EndKind H`: an orbit with a sign, or a point; `neckModel`: the trivial cylinder or the constant map.
* `neckModel_reflect`, `DecaysBoth.reflect`: the form of a map on a neck read from the other side.
* **`exists_limit_of_near`**: if the maps `F_n` have the form of one model with constants `c_n, m_n, q_n`, and `F_n - σ_n` converges, then `c_n - σ_n` converges, and the limit has the form of the model with the limits of the constants.
* `NeckCoord`, `SpecialForm`: coordinates and forms of a sequence of maps at a special point; `NodeForms`, `MarkedForms`: all nodal points with the relations between the two sides, and all marked points.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric MeasureTheory
open scoped ContDiff Manifold ENNReal
open GWMemoir GWMemoir.General SFT.Orbit SFT.Compactness SFT.Filler

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT.Compactness

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {k : ℕ} {H : StableHamiltonian E Q k} {N : ℕ}

/-- The forms of a map at a special point: an orbit with a sign, or `none` for a point. -/
abbrev EndKind (H : StableHamiltonian E Q k) : Type := Option (orbits H × Bool)

/-- The form on the other side of a neck. -/
def EndKind.flip (κ : EndKind H) : EndKind H := κ.map fun x => (x.1, !x.2)

/-- The slope `± T` of the `ℝ`-component, `0` for a point. -/
def EndKind.slope : EndKind H → ℝ
  | none => 0
  | some (P, b) => sgn b * P.1.T

/-- The winding `± k` around the simple orbit, `0` for a point. -/
def EndKind.wind : EndKind H → ℤ
  | none => 0
  | some (P, b) => sgnK b P.1.k

/-- **The model**: the trivial cylinder `(± T s + c, Φ(γ(± k t + m)))` over the representative `rep P`, or the constant map `(c, Φ q)`. -/
def neckModel (Φ : Q → RN N) (κ : EndKind H) (c m : ℝ) (q : Q) : ℝ × ℝ → SFT.Tgt N :=
  match κ with
  | none => fun _ => (c, Φ q)
  | some (P, _) => stdEnd (loopR (Φ ∘ (rep P.1).1)) κ.slope κ.wind c m

section Model

variable {Φ : Q → RN N} {κ : EndKind H}

theorem EndKind.flip_flip (κ : EndKind H) : κ.flip.flip = κ := by
  rcases κ with _ | ⟨P, b⟩
  · rfl
  · simp [EndKind.flip]

theorem EndKind.slope_flip (κ : EndKind H) : κ.flip.slope = -κ.slope := by
  rcases κ with _ | ⟨P, b⟩
  · exact neg_zero.symm
  · cases b <;> simp [EndKind.flip, EndKind.slope, sgn_true, sgn_false]

theorem EndKind.wind_flip (κ : EndKind H) : κ.flip.wind = -κ.wind := by
  rcases κ with _ | ⟨P, b⟩
  · exact neg_zero.symm
  · cases b <;> simp [EndKind.flip, EndKind.wind, sgnK]

theorem loopR_int (γ : S¹ → RN N) (t : ℝ) (j : ℤ) : loopR γ (t + j) = loopR γ t := by
  have h : ((j : ℝ) : S¹) = 0 := (AddCircle.coe_eq_zero_iff 1).2 ⟨j, by simp⟩
  rw [loopR, loopR, AddCircle.coe_add, h, add_zero]

/-- The model with the constant `c` taken out. -/
theorem neckModel_shift (κ : EndKind H) (c m : ℝ) (q : Q) (p : ℝ × ℝ) : neckModel Φ κ c m q p = (c, 0) + neckModel Φ κ 0 m q p := by
  rcases κ with _ | ⟨P, b⟩
  · exact Prod.ext (add_zero c).symm (zero_add _).symm
  · exact Prod.ext (show _ + c = c + (_ + 0) by ring) (zero_add _).symm

/-- The `ℝ`-component of the model. -/
theorem neckModel_fst (κ : EndKind H) (c m : ℝ) (q : Q) (p : ℝ × ℝ) : (neckModel Φ κ c m q p).1 = κ.slope * p.1 + c := by
  rcases κ with _ | ⟨P, b⟩
  · change c = 0 * p.1 + c; ring
  · rfl

theorem neckModel_snd (P : orbits H) (b : Bool) (c m : ℝ) (q : Q) (p : ℝ × ℝ) : (neckModel Φ (some (P, b)) c m q p).2 = loopR (Φ ∘ (rep P.1).1) (EndKind.wind (some (P, b)) * p.2 + m) := rfl

/-- Only the class of `m` mod `1` matters. -/
theorem neckModel_int (κ : EndKind H) (c m : ℝ) (j : ℤ) (q : Q) : neckModel Φ κ c (m + j) q = neckModel Φ κ c m q := by
  rcases κ with _ | ⟨P, b⟩
  · rfl
  · funext p
    refine Prod.ext rfl ?_
    rw [neckModel_snd, neckModel_snd, ← add_assoc, loopR_int]

theorem neckModel_add_one (κ : EndKind H) (c m : ℝ) (q : Q) (s t : ℝ) : neckModel Φ κ c m q (s, t + 1) = neckModel Φ κ c m q (s, t) := by
  rcases κ with _ | ⟨P, b⟩
  · rfl
  · refine Prod.ext rfl ?_
    have h := loopR_int (Φ ∘ (rep P.1).1) (EndKind.wind (some (P, b)) * t + m) (EndKind.wind (some (P, b)))
    rw [neckModel_snd, neckModel_snd, ← h]
    congr 1; ring

/-- **The model read from the other side of a neck** of length `R` and angle `ϑ`. -/
theorem neckModel_reflect (κ : EndKind H) (c m : ℝ) (q : Q) (R ϑ : ℝ) (p : ℝ × ℝ) :
    neckModel Φ κ c m q (R - p.1, ϑ - p.2) = neckModel Φ κ.flip (c + κ.slope * R) (m + κ.wind * ϑ) q p := by
  rcases κ with _ | ⟨P, b⟩
  · refine Prod.ext ?_ rfl
    change c = c + 0 * R; ring
  · have h1 := EndKind.slope_flip (some (P, b))
    have h2 := EndKind.wind_flip (some (P, b))
    refine Prod.ext ?_ ?_
    · change EndKind.slope (some (P, b)) * (R - p.1) + c = EndKind.slope (EndKind.flip (some (P, b))) * p.1 + (c + EndKind.slope (some (P, b)) * R)
      rw [h1]; ring
    · refine (neckModel_snd P b c m q _).trans (Eq.trans ?_ (neckModel_snd P (!b) _ _ q p).symm)
      change _ = loopR _ ((EndKind.wind (EndKind.flip (some (P, b))) : ℝ) * p.2 + (m + EndKind.wind (some (P, b)) * ϑ))
      rw [h2]; congr 1; push_cast; ring

/-- A map which is equal to a decaying map on its domain. -/
theorem _root_.SFT.DecaysOn.congr' {S C μ R : ℝ} {fin : Prop} {f g : ℝ × ℝ → SFT.Tgt N} (h : DecaysOn S C μ fin R f) (h' : ∀ p : ℝ × ℝ, S < p.1 → (fin → p.1 < R / 2 + 2) → g p = f p) : DecaysOn S C μ fin R g := by
  have hO := isOpen_decay S fin R
  have e : ∀ p : ℝ × ℝ, S < p.1 → (fin → p.1 < R / 2 + 2) → g =ᶠ[𝓝 p] f := fun p h1 h2 => by
    filter_upwards [hO.mem_nhds ⟨h1, h2⟩] with x hx using h' x hx.1 hx.2
  refine ⟨h.smooth.congr fun p hp => h' p hp.1 hp.2, fun s t h1 h2 => ?_, fun j hj p h1 h2 => ?_⟩
  · rw [h' _ h1 h2, h' _ h1 h2]; exact h.periodic s t h1 h2
  · rw [((e p h1 h2).iteratedFDeriv ℝ j).self_of_nhds]; exact h.bound j hj p h1 h2

/-- A rotation of a decaying map. -/
theorem _root_.SFT.DecaysOn.rotate {S C μ R : ℝ} {fin : Prop} {f : ℝ × ℝ → SFT.Tgt N} (h : DecaysOn S C μ fin R f) (τ : ℝ) : DecaysOn S C μ fin R fun p => f (p + (0, τ)) := by
  have e : ∀ p : ℝ × ℝ, (p + (0, τ)).1 = p.1 := fun p => add_zero _
  refine ⟨h.smooth.comp (contDiff_id.add contDiff_const).contDiffOn fun p hp => ⟨by rw [e]; exact hp.1, by rw [e]; exact hp.2⟩, fun s t h1 h2 => ?_, fun j hj p h1 h2 => ?_⟩
  · have a1 := h.periodic s (t + τ) h1 h2
    have a2 : ((s, t + 1) + (0, τ) : ℝ × ℝ) = (s, t + τ + 1) := Prod.ext (add_zero _) (by change t + 1 + τ = _; ring)
    have a3 : ((s, t) + (0, τ) : ℝ × ℝ) = (s, t + τ) := Prod.ext (add_zero _) rfl
    rw [a2, a3, a1]
  · rw [iteratedFDeriv_comp_add_right]
    have := h.bound j hj (p + (0, τ)) (by rw [e]; exact h1) (by rw [e]; exact h2)
    rwa [e] at this

/-- **The form from the other side of the neck.** -/
theorem DecaysBoth.reflect {S C μ R ϑ : ℝ} {fin : Prop} (hf : fin) {F F' : ℝ × ℝ → SFT.Tgt N} {c m : ℝ} {q : Q} (h : DecaysBoth S C μ fin R F (neckModel Φ κ c m q)) (hF' : ∀ p : ℝ × ℝ, S < p.1 → p.1 < R - S → F' p = F (R - p.1, ϑ - p.2)) (hS : 2 * S + 4 ≤ R) :
    DecaysBoth S C μ fin R F' (neckModel Φ κ.flip (c + κ.slope * R) (m + κ.wind * ϑ) q) := by
  refine ⟨(h.right hf ϑ).congr' fun p h1 h2 => ?_, fun _ ϑ' => (h.left.rotate (ϑ - ϑ')).congr' fun p h1 h2 => ?_⟩
  · rw [hF' p h1 (by linarith [h2 hf]), neckModel_reflect]
  · have h3 := h2 hf
    have e1 : ((R - (R - p.1, ϑ' - p.2).1, ϑ - (R - p.1, ϑ' - p.2).2) : ℝ × ℝ) = p + (0, ϑ - ϑ') := Prod.ext (by change R - (R - p.1) = p.1 + 0; ring) (by change ϑ - (ϑ' - p.2) = p.2 + (ϑ - ϑ'); ring)
    rw [hF' (R - p.1, ϑ' - p.2) (by change S < R - p.1; linarith) (by change R - p.1 < R - S; linarith), ← neckModel_reflect, e1]

variable (hΦ : IsProperEmbedding E Φ)
include hΦ

omit [FiniteDimensional ℝ E] in
theorem contDiff_loopR (γ : EmbeddedLoop E Q) : ContDiff ℝ ∞ (loopR (Φ ∘ γ.1)) := (hΦ.contMDiff.comp γ.2.smooth).contDiff

theorem contDiff_neckModel (κ : EndKind H) (c m : ℝ) (q : Q) : ContDiff ℝ ∞ (neckModel Φ κ c m q) := by
  rcases κ with _ | ⟨P, b⟩
  · exact contDiff_const
  · exact contDiff_stdEnd (contDiff_loopR hΦ _) _ _ _ _

/-- **The model depends continuously on the constants**, with all derivatives. -/
theorem pointJetConv_neckModel (κ : EndKind H) {ι : Type*} {l : Filter ι} {c m : ι → ℝ} {q : ι → Q} {c₀ m₀ : ℝ} {q₀ : Q} (hc : Tendsto c l (𝓝 c₀)) (hm : Tendsto m l (𝓝 m₀)) (hq : Tendsto q l (𝓝 q₀)) (p : ℝ × ℝ) :
    PointJetConv ⊤ l (fun i => neckModel Φ κ (c i) (m i) (q i)) (neckModel Φ κ c₀ m₀ q₀) p := by
  rcases κ with _ | ⟨P, b⟩
  · exact PointJetConv.of_const (hc.prodMk_nhds ((hΦ.contMDiff.continuous.tendsto q₀).comp hq))
  · have h1 : PointJetConv ⊤ l (fun i (p : ℝ × ℝ) => ((c i, m i), p)) (fun p => ((c₀, m₀), p)) p :=
      (PointJetConv.of_const (hc.prodMk_nhds hm)).prodMk (PointJetConv.const (Eventually.of_forall fun _ => contDiffAt_id))
    have h2 : ContDiff ℝ ∞ fun x : (ℝ × ℝ) × ℝ × ℝ => ((EndKind.slope (some (P, b)) * x.2.1 + x.1.1, loopR (Φ ∘ (rep P.1).1) (EndKind.wind (some (P, b)) * x.2.2 + x.1.2)) : SFT.Tgt N) :=
      ((contDiff_const.mul (contDiff_fst.comp contDiff_snd)).add (contDiff_fst.comp contDiff_fst)).prodMk
        ((contDiff_loopR hΦ _).comp ((contDiff_const.mul (contDiff_snd.comp contDiff_snd)).add (contDiff_snd.comp contDiff_fst)))
    exact h1.smooth_comp (Eventually.of_forall fun _ => h2.contDiffAt)

/-- **The limit of maps which have the form of one model**: if `F_n - σ_n` converges with all derivatives, `F_n` differs from the model with the constants `c_n, m_n, q_n` by `C e^{-μ d}`, and `m_n, q_n` converge, then `c_n - σ_n` converges, and the limit differs from the model with the limits of the
constants by `C e^{-μ s}`. -/
theorem exists_limit_of_near {S C μ : ℝ} (hμ : 0 < μ) {fin : ℕ → Prop} {R σ c m : ℕ → ℝ} {q : ℕ → Q} {F : ℕ → ℝ × ℝ → SFT.Tgt N} {F₀ : ℝ × ℝ → SFT.Tgt N} {m₀ : ℝ} {q₀ : Q}
    (near : ∀ᶠ n in atTop, DecaysBoth S C μ (fin n) (R n) (F n) (neckModel Φ κ (c n) (m n) (q n))) (hR : ∀ r : ℝ, ∀ᶠ n in atTop, fin n → r < R n)
    (hm : Tendsto m atTop (𝓝 m₀)) (hq : Tendsto q atTop (𝓝 q₀)) (conv : ∀ p : ℝ × ℝ, S < p.1 → PointJetConv ⊤ atTop (fun n p => F n p - ((σ n, 0) : SFT.Tgt N)) F₀ p) :
    ∃ c₀, Tendsto (fun n => c n - σ n) atTop (𝓝 c₀) ∧ DecaysOn S C μ False 0 fun p => F₀ p - neckModel Φ κ c₀ m₀ q₀ p := by
  have hR' : ∀ p : ℝ × ℝ, ∀ᶠ n in atTop, fin n → p.1 < R n / 2 + 2 := fun p => (hR (2 * p.1)).mono fun n h hf => by linarith [h hf]
  have hpt : ∀ p : ℝ × ℝ, Tendsto (fun n : ℕ => (n, p)) atTop (atTop ×ˢ 𝓝 p) := fun p => tendsto_id.prodMk tendsto_const_nhds
  -- the constants
  have h1 : ∀ s, S < s → ∀ᶠ n in atTop, |(c n - σ n) - ((F₀ (s, 0)).1 - κ.slope * s)| ≤ C * Real.exp (-(μ * s)) + Real.exp (-s) := fun s hs => by
    have a1 : Tendsto (fun n => F n (s, 0) - ((σ n, 0) : SFT.Tgt N)) atTop (𝓝 (F₀ (s, 0))) := (conv (s, 0) hs).tendsto_zero.comp (hpt _)
    have a2 : Tendsto (fun n => (F n (s, 0)).1 - σ n) atTop (𝓝 (F₀ (s, 0)).1) := (continuous_fst.tendsto _).comp a1
    filter_upwards [near, hR' (s, 0), Metric.tendsto_nhds.1 a2 (Real.exp (-s)) (Real.exp_pos _)] with n b1 b2 b3
    have b4 := b1.left.bound 0 (by norm_num) (s, 0) hs b2
    rw [norm_iteratedFDeriv_zero] at b4
    have b5 := (norm_fst_le _).trans b4
    rw [Prod.fst_sub, neckModel_fst, Real.norm_eq_abs] at b5
    rw [Real.dist_eq] at b3
    have b6 := abs_le.1 b5
    have b7 := abs_lt.1 b3
    dsimp only at b6
    rw [abs_le]; constructor <;> linarith [b6.1, b6.2, b7.1, b7.2]
  have h2 : Tendsto (fun s : ℝ => C * Real.exp (-(μ * s)) + Real.exp (-s)) atTop (𝓝 0) := by
    have a1 : Tendsto (fun s : ℝ => Real.exp (-(μ * s))) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hμ)
    simpa using (a1.const_mul C).add Real.tendsto_exp_neg_atTop_nhds_zero
  have h3 : CauchySeq fun n => c n - σ n := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨s, hs, hsS⟩ := ((h2.eventually_lt_const (half_pos hε)).and (eventually_gt_atTop S)).exists
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (h1 s hsS)
    refine ⟨n₀, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have a1 := abs_le.1 (hn₀ n hn)
    have a2 := abs_le.1 (hn₀ n₀ le_rfl)
    rw [abs_lt]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  obtain ⟨c₀, hc₀⟩ := cauchySeq_tendsto_of_complete h3
  -- the remainders
  have h4 : ∀ p : ℝ × ℝ, S < p.1 → PointJetConv ⊤ atTop (fun n p => F n p - neckModel Φ κ (c n) (m n) (q n) p) (fun p => F₀ p - neckModel Φ κ c₀ m₀ q₀ p) p := fun p hp => by
    have a1 := ((conv p hp).prodMk (pointJetConv_neckModel hΦ κ hc₀ hm hq p)).smooth_comp (g₂ := fun x : SFT.Tgt N × SFT.Tgt N => x.1 - x.2) (Eventually.of_forall fun _ => contDiffAt_fst.sub contDiffAt_snd)
    refine a1.congr (Eventually.of_forall fun x => ?_) EventuallyEq.rfl
    dsimp only
    rw [neckModel_shift κ (c x.1), neckModel_shift κ (c x.1 - σ x.1)]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_sub, Prod.fst_add]; ring
    · simp only [Prod.snd_sub, Prod.snd_add]; abel
  refine ⟨c₀, hc₀, ⟨fun p hp => ((h4 p hp.1).smooth_lim.self_of_nhds).contDiffWithinAt, fun s t hs _ => ?_, fun j hj p hp _ => ?_⟩⟩
  · have a1 : ∀ t, Tendsto (fun n => F n (s, t) - neckModel Φ κ (c n) (m n) (q n) (s, t)) atTop (𝓝 (F₀ (s, t) - neckModel Φ κ c₀ m₀ q₀ (s, t))) := fun t => (h4 (s, t) hs).tendsto_zero.comp (hpt _)
    refine tendsto_nhds_unique_of_eventuallyEq (a1 (t + 1)) (a1 t) ?_
    filter_upwards [near, hR' (s, 0)] with n b1 b2 using b1.left.periodic s t hs b2
  · have a1 : Tendsto (fun n => ‖iteratedFDeriv ℝ j (fun p => F n p - neckModel Φ κ (c n) (m n) (q n) p) p‖) atTop (𝓝 ‖iteratedFDeriv ℝ j (fun p => F₀ p - neckModel Φ κ c₀ m₀ q₀ p) p‖) :=
      (((h4 p hp).tendsto j le_top).comp (hpt p)).norm
    refine le_of_tendsto a1 ?_
    filter_upwards [near, hR' p] with n b1 b2 using b1.left.bound j hj p hp b2

end Model

/-- The length `(1/2π) log(1/|c|)` of a neck. -/
def neckLen (c : ℂ) : ℝ := -Real.log ‖c‖ / (2 * Real.pi)

/-- **The reading of a map** in polar coordinates `z = e^{-2π(s+it)}` along `ζ : ℂ → S`. -/
def neckRead {S : Type} (Φ : Q → RN N) (a : S → ℝ) (u : S → Q) (ζ : ℂ → S) (p : ℝ × ℝ) : SFT.Tgt N := (a (ζ (expPolar p)), Φ (u (ζ (expPolar p))))

section Forms

variable {M : ℕ} {Y : ℕ → NodalSurface M}

/-- **Coordinates at the special point `x`** for the surfaces `Y_n`: maps `ζ_n` of a disc into `X` which converge to `χ⁻¹` with all derivatives, such that `z ↦ D.toY n (ζ_n z)` is the inverse of a holomorphic chart of `Y_n` on `|c_n|/ρ < |z| < ρ`.  At a nodal point
`ζ_n = χ⁻¹`; at a marked point the structures `k_n` need not be equal to `j` near `x`, and `ζ_n` is `χ⁻¹` up to a small correction, whose inverse is `g_n`. -/
structure NeckCoord (D : GluedSeq Y) (x : D.X.S) (χ : OpenPartialHomeomorph D.X.S ℂ) (ζ : ℕ → ℂ → D.X.S) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  le_one : ρ ≤ 1
  center : ∀ n, ζ n 0 = x
  conv : ∀ z ∈ ball (0 : ℂ) ρ, SmoothConvAt ℂ E2 atTop ζ χ.symm z
  inv : ∃ g : ℕ → ℂ → ℂ, (∀ n, g n 0 = 0) ∧ SmoothConvAt ℂ ℂ atTop g (fun z => z) 0 ∧ ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 0, ζ p.1 (g p.1 p.2) = χ.symm p.2
  chart : ∀ᶠ n in atTop, ∃ φ : OpenPartialHomeomorph (Y n).S ℂ, HolChart (Y n).j φ ∧ annulus (‖parAt x (D.c n)‖ / ρ) ρ ⊆ φ.target ∧ ∀ z, φ.symm z = D.toY n (ζ n z)

/-- **The form of the maps at a special point** `x` in the coordinates `ζ`.  For large `n` the map `F_n` differs on the neck, or on the punctured disc, from the model with the constants `c_n, m_n, q_n` by at most `C e^{-μ d}`, `d` the distance from the ends, with three derivatives; the constants
converge, `c_n` after subtraction of the shift; and the limit differs from the model with the limits of the constants by at most `C e^{-μ s}`. -/
structure SpecialForm (D : GluedSeq Y) (Φ : Q → RN N) (a : ∀ n, (Y n).S → ℝ) (u : ∀ n, (Y n).S → Q) (σ : ℕ → D.X.S → ℝ) (a₀ : D.X.S → ℝ) (u₀ : D.X.S → Q) (x : D.X.S) (χ : OpenPartialHomeomorph D.X.S ℂ) (ζ : ℕ → ℂ → D.X.S)
    (κ : EndKind H) (S C μ : ℝ) (c m : ℕ → ℝ) (q : ℕ → Q) (c₀ m₀ : ℝ) (q₀ : Q) : Prop where
  near : ∀ᶠ n in atTop, DecaysBoth S C μ (parAt x (D.c n) ≠ 0) (neckLen (parAt x (D.c n))) (neckRead Φ (a n) (u n) fun z => D.toY n (ζ n z)) (neckModel Φ κ (c n) (m n) (q n))
  lim : DecaysOn S C μ False 0 fun p => neckRead Φ a₀ u₀ χ.symm p - neckModel Φ κ c₀ m₀ q₀ p
  shift : Tendsto (fun n => c n - σ n x) atTop (𝓝 c₀)
  angle : Tendsto m atTop (𝓝 m₀)
  point : Tendsto q atTop (𝓝 q₀)

/-- The rates: larger than the weight at an orbit, at a point a given number. -/
def EndKind.rate (μ : orbits H → Bool → ℝ) (μ₀ : ℝ) : EndKind H → ℝ
  | none => μ₀
  | some (P, b) => μ P b

/-- **The forms at the nodal points**, with the coordinates of the discs. -/
structure NodeForms (D : GluedSeq Y) (B : ∀ n, BuildingData H (NodedSurface.ofNodal (Y n))) (Φ : Q → RN N) (σ : ℕ → D.X.S → ℝ) (a₀ : D.X.S → ℝ) (u₀ : D.X.S → Q) (rate : EndKind H → ℝ)
    (κ : nodalPts D.X → EndKind H) (c₀ m₀ ϑ₀ : nodalPts D.X → ℝ) (q₀ : nodalPts D.X → Q) : Prop where
  /-- the parameter of a pair is `0` for all `n` or for no `n` -/
  par : ∀ y, (∀ n, (D.c n).at' y = 0) ∨ ∀ n, (D.c n).at' y ≠ 0
  form : ∀ y, ∃ (S C : ℝ) (c m : ℕ → ℝ) (q : ℕ → Q), SpecialForm D Φ (fun n => (B n).a) (fun n => (B n).u) σ a₀ u₀ y.1 (D.𝒟.chart y) (fun _ => (D.𝒟.chart y).symm) (κ y) S C (rate (κ y)) c m q (c₀ y) (m₀ y) (q₀ y)
  /-- the kinds, the angles and the points on the two sides -/
  kind : ∀ y, κ (partner y) = (κ y).flip
  angle_eq : ∀ y, ϑ₀ (partner y) = ϑ₀ y
  angle : ∀ y, (m₀ (partner y) : S¹) = ((m₀ y + (κ y).wind * ϑ₀ y : ℝ) : S¹)
  point : ∀ y, q₀ (partner y) = q₀ y
  /-- the shifts at a pair which is glued, or of kind `none` -/
  shift : ∀ y, (∀ n, (D.c n).at' y ≠ 0) ∨ κ y = none → Tendsto (fun n => σ n (partner y).1 - σ n y.1 - (κ y).slope * neckLen ((D.c n).at' y)) atTop (𝓝 (c₀ y - c₀ (partner y)))
  /-- the angle of a pair which is glued -/
  dir : ∀ y, (∀ n, (D.c n).at' y ≠ 0) → Tendsto (fun n => (D.c n).at' y / (‖(D.c n).at' y‖ : ℂ)) atTop (𝓝 (expPolar (0, ϑ₀ y)))
  /-- a pair which is not glued is an inner node or an interface of `F_n` -/
  node : ∀ y, (∀ n, (D.c n).at' y = 0) → κ y = none → ∀ᶠ n in atTop, D.toY n y.1 ∉ (B n).punct
  iface : ∀ y, (∀ n, (D.c n).at' y = 0) → ∀ P b, κ y = some (P, b) → ∀ᶠ n in atTop, (B n).orbit (D.toY n y.1) = some P ∧
    (if b then (B n).IsIface (D.toY n y.1) (D.toY n (partner y).1) else (B n).IsIface (D.toY n (partner y).1) (D.toY n y.1))
  /-- the angles of `F_n` at an interface, in charts of `Y_n` whose inverses are the coordinates of the discs, converge -/
  angleNum : ∀ y, (∀ n, (D.c n).at' y = 0) → ∀ P, κ y = some (P, true) → ∃ r : ℕ → Circle, Tendsto (fun n => (r n : ℂ)) atTop (𝓝 (expPolar (0, ϑ₀ y))) ∧
    ∀ᶠ n in atTop, ∀ φ φ' : OpenPartialHomeomorph (Y n).S ℂ, HolChart (Y n).j φ → HolChart (Y n).j φ' → ball 0 1 ⊆ φ.target → ball 0 1 ⊆ φ'.target → (∀ z ∈ ball (0 : ℂ) 1, φ.symm z = D.toY n ((D.𝒟.chart y).symm z)) →
      (∀ z ∈ ball (0 : ℂ) 1, φ'.symm z = D.toY n ((D.𝒟.chart (partner y)).symm z)) →
      AngleNum (NodedSurface.ofNodal (Y n)) ((B n).angle (D.toY n y.1) (D.toY n (partner y).1)) φ φ' (D.toY n y.1) (D.toY n (partner y).1) (r n)

/-- **The forms at the marked points.** -/
structure MarkedForms (D : GluedSeq Y) (B : ∀ n, BuildingData H (NodedSurface.ofNodal (Y n))) (Φ : Q → RN N) (σ : ℕ → D.X.S → ℝ) (a₀ : D.X.S → ℝ) (u₀ : D.X.S → Q) (rate : EndKind H → ℝ) (χ : Fin M → OpenPartialHomeomorph D.X.S ℂ)
    (κ : Fin M → EndKind H) (c₀ m₀ : Fin M → ℝ) (q₀ : Fin M → Q) : Prop where
  form : ∀ i, ∃ (ζ : ℕ → ℂ → D.X.S) (ρ : ℝ), NeckCoord D (D.X.marked i) (χ i) ζ ρ ∧ ∃ (S C : ℝ) (c m : ℕ → ℝ) (q : ℕ → Q),
    SpecialForm D Φ (fun n => (B n).a) (fun n => (B n).u) σ a₀ u₀ (D.X.marked i) (χ i) ζ (κ i) S C (rate (κ i)) c m q (c₀ i) (m₀ i) (q₀ i)
  smooth : ∀ i, κ i = none → ∀ᶠ n in atTop, (Y n).marked i ∉ (B n).punct
  punct : ∀ i P b, κ i = some (P, b) → ∀ᶠ n in atTop, (B n).orbit ((Y n).marked i) = some P ∧ (if b then (Y n).marked i ∈ (B n).pos else (Y n).marked i ∈ (B n).neg)

end Forms

end SFT.Compactness
