import GWMemoir.General.CompactnessContractionFamily
import GWMemoir.General.CompactnessContractionGluing
import GWMemoir.General.CompactnessChangeOfDisks

/-!
# Detaching a sphere from the presentation of a sequence of glued surfaces

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Remark 4.10.  Let the noded surfaces `Y_n` be glued
surfaces of `X`, with a sphere attached at the point `x`, such that the parameters at the pair of `x` do not vanish.  Then the
`Y_n`, for large `n`, are glued surfaces of `X`, and off the sphere both presentations are the same up to a change which
converges to the identity.

## Main results

* `agreesOn_of_attach`: the structures on the discs of the surface with the sphere.
* `GluedPresentation.Detaches`: a presentation over `X` which is the restriction of a presentation over the surface with the sphere.
* **`GluedPresentation.exists_detaches`**: the presentation over `X`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module Metric

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} {X : NodalSurface m} {x : X.S}

lemma agreesOn_of_attach {𝒟 : SmallDiskStructure X} {ψ : OpenPartialHomeomorph X.S ℂ} {l : SphereScale}
    (h : AttachDisk 𝒟 x ψ) {k : AlmostComplexStructure E2 X.S} (hk : (attachDisks 𝒟 l h).AgreesOn (k.sum jStd)) :
    𝒟.AgreesOn k ∧ ∀ q ∈ ψ.symm '' closedBall 0 1, k.J q = X.j.J q := by
  have h1 : ∀ q ∈ ψ.symm '' closedBall 0 1, k.J q = X.j.J q := fun q hq => by
    obtain ⟨a, b⟩ := h.norm_image.1 hq
    refine hk (nodeBase X x) (Sum.inl q) ?_
    change Sum.inl q ∈ (attachChart 𝒟 x ψ l (nodeBase X x).1).source ∧ ‖attachChart 𝒟 x ψ l (nodeBase X x).1 (Sum.inl q)‖ ≤ 1
    rw [attachChart_base]
    exact ⟨⟨q, a, rfl⟩, by rw [chartInl_apply]; exact b⟩
  refine ⟨fun y q hq => ?_, h1⟩
  by_cases hy : y.1 = x
  · refine h1 q (h.norm_image.2 ?_)
    have := h.nodal y hy
    rw [← this]; exact hq
  · refine hk (nodeOld x y) (Sum.inl q) ?_
    change Sum.inl q ∈ (attachChart 𝒟 x ψ l (nodeOld x y).1).source ∧ ‖attachChart 𝒟 x ψ l (nodeOld x y).1 (Sum.inl q)‖ ≤ 1
    rw [attachChart_old_ne _ _ _ _ hy]
    exact ⟨⟨q, hq.1, rfl⟩, by rw [chartInl_apply]; exact hq.2⟩

namespace GluedPresentation

variable {Y : ℕ → NodalSurface m}

/-- The presentation `R` over `X` is the restriction of the presentation `P` over the surface with the sphere. -/
def Detaches (P : GluedPresentation (attach X x) Y) (R : GluedPresentation X Y) : Prop :=
  ∀ n (q : X.S), (Sum.inl q : X.S ⊕ S2) ∈ P.𝒟.dom (P.c n) → q ∈ R.𝒟.dom (R.c n) ∧ R.toY n q = P.toY n (Sum.inl q : X.S ⊕ S2)

/-- **The presentation without the sphere.** -/
theorem exists_detaches (P : GluedPresentation (attach X x) Y) (h0 : ∀ n, (P.c n).at' (nodeBase X x) ≠ 0) :
    ∃ (N : ℕ) (P₁ : GluedPresentation (attach X x) fun n => Y (n + N)) (R : GluedPresentation X fun n => Y (n + N))
      (ψ : OpenPartialHomeomorph X.S ℂ), (P.shift N).CloseTo P₁ ∧ P₁.Detaches R ∧ AttachDisk R.𝒟 x ψ ∧
        ∀ n, ∀ q ∈ ψ.symm '' closedBall 0 1, (R.k n).J q = X.j.J q := by
  obtain ⟨𝒟, ψ, hψ, Z, F, i1, i2, i3, κ, hκ, hZ, hnod, hmk, hκ0, hκs, hrep, hag⟩ := exists_family_attach X x
  let l : SphereScale := ⟨2, le_refl _⟩
  obtain ⟨N, v, P₁, e1, e2, hv, -, hpar, hcl⟩ := P.exists_change (attachDisks 𝒟 l hψ) (sumFamily x κ) hZ hnod hmk
    (by rw [sumFamily, hκ0]; rfl) hκ hrep (hag.mono fun v hv => attach_agreesOn hψ hv.1 hv.2)
  obtain ⟨𝒟₁, c₁, k₁, ag₁, iso₁, cl₁, kl₁⟩ := P₁
  dsimp only at e1 e2 hpar
  subst e1
  obtain rfl : k₁ = fun n => sumFamily x κ (v n) := funext e2
  have hk := fun n => agreesOn_of_attach hψ (ag₁ n)
  have hc0 : ∀ n, (c₁ n).at' (nodeBase X x) ≠ 0 := fun n h => h0 (n + N) ((hpar n _).1 h)
  choose c Θ hΘ hc using fun n => exists_detachIso (l := l) hψ (c₁ n) (hc0 n) (hk n).1 (hk n).2 (ag₁ n)
  have hκl : Tendsto (fun n => κ (v n)) atTop (𝓝 X.j) := by
    rw [← hκ0]; exact (SmoothJ.continuousAt hκs).tendsto.comp hv
  let R : GluedPresentation X fun n => Y (n + N) :=
    { 𝒟 := 𝒟
      c := c
      k := fun n => κ (v n)
      agrees := fun n => (hk n).1
      iso := fun n => (Θ n).symm.trans (iso₁ n)
      c_lim := fun y => squeeze_zero_norm (fun n => hc n y) (by simpa using (cl₁ (nodeOld x y)).norm)
      k_lim := hκl }
  refine ⟨N, _, R, ψ, hcl, fun n q hq => ⟨(hΘ n q hq).1, ?_⟩, hψ, fun n => (hk n).2⟩
  change (iso₁ n).φ ((Θ n).φ.symm (𝒟.proj (c n) q)) = (iso₁ n).φ _
  rw [← (hΘ n q hq).2, (Θ n).φ.symm_apply_apply]

end GluedPresentation

end GWMemoir.General
