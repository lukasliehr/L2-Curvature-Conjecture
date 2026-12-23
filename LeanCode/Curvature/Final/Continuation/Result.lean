import Curvature.Final.Continuation.InitialSupply
import Curvature.Introduction.Assembly.InitialDatum
import Curvature.Introduction.Development.LeafEstimates
import Curvature.Terminal.RestartFamily.Result

/-!
# Reaching the closed low time

Proposition `st:main:continuation`. The bounds of the observer sums and of the volume radius are
assumed on every closed development of the datum with endpoint at most `T₀`. The endpoints reached
in the chosen spacetime universe form a nonempty subset of `(0,T₀]`. The recovery on a leaf turns
the assumed bounds into bounds of the second form and of all intrinsic sizes, chosen before the
endpoints. One restart past the supremum `b` of the endpoints would give a larger endpoint if
`b < T₀`. The cut at `b = T₀` of this same restart has one weighted continuous end atlas with
compact core over the whole closed interval.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 1024

namespace Curvature.Final

open DivCurl.MaximalVacuum (leafCost leafCost_nonneg)
open Propagation (CutDevelopment)
open Restart.GraphSlab (lengthSup)
open Terminal.RestartFamily (Witness continued cutTo lengthSup_le_iff)

universe u z

namespace Continuation

variable {D : MaximalData.{u}}

/-- The endpoints in `(0,T₀]` of the closed developments in the universe `z`. -/
def endpoints (D : MaximalData.{u}) (T₀ : ℝ) : Set ℝ :=
  {d | d ∈ Ioc 0 T₀ ∧ Nonempty (CutDevelopment.{u,z} D d)}

/-- The bounds of the hypothesis on one closed development. -/
def Controlled {d : ℝ} (P : CutDevelopment.{u,z} D d) (C : ℝ) (A : ℕ → ℝ) : Prop :=
  ∀ s : P.J, P.dev.H s 0 ≤ ENNReal.ofReal C ∧ ENNReal.ofReal C⁻¹ ≤ P.dev.radius s ∧
    ∀ m, 1 ≤ m → P.dev.H s m ≤ ENNReal.ofReal (A m)

/-- The bound of all intrinsic sizes through order `max 1 q`. It is chosen before the endpoint
and the development. -/
def intrinsicBound {C : ℝ} (hC : 0 < C) (A : ℕ → ℝ) (q : ℕ) : ℝ :=
  leafCost (max 1 q) C (A (max 1 q)) (inv_pos.mpr hC)

theorem intrinsicBound_nonneg {C : ℝ} (hC : 0 < C) (A : ℕ → ℝ) (q : ℕ) :
    0 ≤ intrinsicBound hC A q := leafCost_nonneg _ hC.le _ _

/-- The recovery on all leaves of one development, with the bounds chosen before. -/
theorem Controlled.recovered {d C : ℝ} {A : ℕ → ℝ} {P : CutDevelopment.{u,z} D d} (hC : 0 < C)
    (hA : ∀ m, 1 ≤ m → 0 ≤ A m) (h : Controlled P C A) (s : P.J) :
    lengthSup (P.dev.datum s) ≤ ENNReal.ofReal (intrinsicBound hC A 0) ∧
      ∀ q, (P.dev.datum s).P q ≤ ENNReal.ofReal (intrinsicBound hC A q) := by
  obtain ⟨h₀,hv,hm⟩ := h s
  have hr (q : ℕ) := P.dev.recovery_at (m := max 1 q) P.admissible hC.le
    (hA _ (le_max_left 1 q)) (inv_pos.mpr hC) s h₀ hv (hm _ (le_max_left 1 q))
  exact ⟨(lengthSup_le_iff (intrinsicBound_nonneg hC A 0)).mpr ((hr 0).2 (le_max_left 1 0)),
    fun q => ((P.dev.datum s).P_mono (le_max_right 1 q)).trans (hr q).1⟩

/-- **Continuation to a prescribed closed time.** Only asymptotic flatness and the finiteness of
all intrinsic sizes of the datum are used. -/
theorem closed_development (h : D.AsymptoticallyFlat) (hP : ∀ j, D.P j < ⊤) {T₀ C : ℝ}
    (hT : 0 < T₀) (hC : 0 < C) {A : ℕ → ℝ} (hA : ∀ m, 1 ≤ m → 0 ≤ A m)
    (hB : ∀ d ∈ Ioc 0 T₀, ∀ P : CutDevelopment.{u,z} D d, Controlled P C A) :
    ∃ (P : CutDevelopment.{u,z} D T₀) (E : P.dev.space.EndAtlas univ),
      IsCompact E.core ∧ E.WeightedContinuous := by
  obtain ⟨H,hω,hσ,δ,A₀,hδ,-,P₀,-⟩ := initial_supply h hP
  let 𝓑 := endpoints.{u,z} D T₀
  have hne : 𝓑.Nonempty := by
    have hm : 0 < min δ T₀ := lt_min hδ hT
    exact ⟨min δ T₀,⟨hm,min_le_right _ _⟩,closed_copy (cutTo P₀ hm (min_le_left _ _))⟩
  have hb : BddAbove 𝓑 := ⟨T₀,fun d hd => hd.1.2⟩
  obtain ⟨Δ,P,-,-,hΔ,-,-,-,-,h₁,h₂,E,hE,hw⟩ := continued.{u,0,0,z,z} H hω hσ (𝓓 := 𝓑)
    (fun d hd => hd.1.1) hne hb (intrinsicBound_nonneg hC A 0) (intrinsicBound_nonneg hC A)
    fun d hd => hd.2.elim fun Q => ⟨Witness.ofCut Q,fun s _ =>
      (hB d hd.1 Q).recovered hC hA s⟩
  have hle : sSup 𝓑 ≤ T₀ := csSup_le hne fun d hd => hd.1.2
  have he : sSup 𝓑 = T₀ := by
    refine hle.antisymm (not_lt.mp fun hlt => ?_)
    have hc : sSup 𝓑 < min (sSup 𝓑+2*Δ) T₀ := lt_min (by linarith) hlt
    exact hc.not_ge (le_csSup hb ⟨⟨h₁.trans hc,min_le_right _ _⟩,
      ⟨cutTo P (h₁.trans hc) (min_le_left _ _)⟩⟩)
  exact Eq.subst (motive := fun r => ∃ (P : CutDevelopment.{u,z} D r)
    (E : P.dev.space.EndAtlas univ), IsCompact E.core ∧ E.WeightedContinuous) he
      ⟨cutTo P h₁ h₂,E,hE,hw⟩

end Continuation

/-- **Reaching the closed low time** (`st:main:continuation`). Let a datum at `(M,ν)` with all sizes
finite and real numbers `T₀ > 0`, `C ≥ 1` and `A m ≥ 0`, `m ≥ 1`, be given. Suppose that on every
smooth admissible normalized maximal development of the datum over `[0,d]`, `0 < d ≤ T₀`, with a
spacetime in the universe `z`, all full leaves satisfy the three bounds. Then there is such a
development over `[0,T₀]` in the same universe, with one weighted continuous end atlas over the
whole closed interval whose core is compact. -/
theorem continuation {M ν : ℝ} (B : BoundedDatum.{u} M ν) {T₀ C : ℝ} (hT : 0 < T₀) (hC : 1 ≤ C)
    {A : ℕ → ℝ} (hA : ∀ m, 1 ≤ m → 0 ≤ A m)
    (h : ∀ d, 0 < d → d ≤ T₀ → ∀ (P : CutDevelopment.{u,z} B.data d) (s : P.J),
      P.dev.H s 0 ≤ ENNReal.ofReal C ∧ ENNReal.ofReal C⁻¹ ≤ P.dev.radius s ∧
        ∀ m, 1 ≤ m → P.dev.H s m ≤ ENNReal.ofReal (A m)) :
    ∃ (P : CutDevelopment.{u,z} B.data T₀) (E : P.dev.space.EndAtlas univ),
      IsCompact E.core ∧ E.WeightedContinuous :=
  Continuation.closed_development B.asymptoticallyFlat B.finite hT (zero_lt_one.trans_le hC) hA
    fun d hd P => h d hd.1 hd.2 P

end Curvature.Final
