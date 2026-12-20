import Curvature.Geometry.Ambient
import Curvature.Geometry.Ricci

/-!
# Intrinsic curvature on a manifold

The lower rank in `st:zp-s001:initial-size` is the covariant tensor `Ric`.
Its jets start at rank two. These formulas also apply to spacetime Ricci
and hence to vacuum at an included time face.
-/

open Module Set
open scoped ContDiff Manifold

noncomputable section

namespace Curvature

open Chart

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace K N]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Ambient tangent-space inputs to the Ricci hierarchy in a particular chart. -/
def ricciJetInChart (I : ModelWithCorners ℝ E H) (a : M) (G : E → Form E) (j : ℕ) (p : M) :
    ContinuousMultilinearMap ℝ (fun _ : Fin (2 + j) => TangentSpace I p) ℝ :=
  (covJet (christoffel G) (covTwo (E := E) ∘ ricci G) j (extChartAt I a p)).compContinuousLinearMap
    (fun _ => chartD I a p)

variable [IsManifold I 1 M] [IsManifold J 1 N]
    {g : BilinearField I M} {h : BilinearField J N}
    {a p : M} {b : N} {Φ : M → N} {f : E → F} {W : Set E}
    {G : E → Form E} {G' : F → Form F} {U : Set E} {V : Set F}

theorem ChartRepresentative.ricciJet_map (R : ChartRepresentative I J Φ a b p f W)
    (A : MetricRepresentative I g a p G U) (B : MetricRepresentative J h b (Φ p) G' V)
    (hΦ : MDifferentiable I J Φ) (hdim : finrank ℝ E = finrank ℝ F)
    (hiso : ∀ z u v, g z u v = h (Φ z) (mfderiv I J Φ z u) (mfderiv I J Φ z v))
    (j : ℕ) (v : Fin (2 + j) → TangentSpace I p) :
    ricciJetInChart I a G j p v =
      ricciJetInChart J b G' j (Φ p) (fun i => mfderiv I J Φ p (v i)) := by
  obtain ⟨_, hp, P⟩ := R.metric_pullback A B hΦ hdim hiso
  have H := P.covJet_map
    ((covTwo (E := E)).contDiff.comp_contDiffOn P.source.smooth_ricci)
    ((covTwo (E := F)).contDiff.comp_contDiffOn P.target.smooth_ricci)
    (fun _ hy v => P.ricci_map hy (v 0) (v 1)) j _ hp (fun i => chartD I a p (v i))
  simp_rw [R.deriv A.source R.mem (hΦ p), R.agrees p A.source R.mem] at H
  exact H

theorem ChartRepresentative.scalar_map (R : ChartRepresentative I J Φ a b p f W)
    (A : MetricRepresentative I g a p G U) (B : MetricRepresentative J h b (Φ p) G' V)
    (hΦ : MDifferentiable I J Φ) (hdim : finrank ℝ E = finrank ℝ F)
    (hiso : ∀ z u v, g z u v = h (Φ z) (mfderiv I J Φ z u) (mfderiv I J Φ z v)) :
    scalarCurvature G (extChartAt I a p) = scalarCurvature G' (extChartAt J b (Φ p)) := by
  obtain ⟨_, hp, P⟩ := R.metric_pullback A B hΦ hdim hiso
  rw [P.scalarCurvature_map hp, R.agrees p A.source R.mem]

namespace SmoothMetric

/-- Ricci and its covariant derivatives. -/
def ricciJet (hg : SmoothMetric I g) (j : ℕ) (p : M) :
    ContinuousMultilinearMap ℝ (fun _ : Fin (2 + j) => TangentSpace I p) ℝ :=
  ricciJetInChart I p (hg.representative p) j p

/-- Scalar curvature of the smooth metric. -/
def scalar (hg : SmoothMetric I g) (p : M) : ℝ :=
  scalarCurvature (hg.representative p) (extChartAt I p p)

/-- Vacuum on a domain, in particular on an open subset as in
`st:geometry:ricci-def`. The pointwise condition also makes sense on a closed cut. -/
def VacuumOn (hg : SmoothMetric I g) (D : Set M) : Prop := ∀ p ∈ D, hg.ricciJet 0 p = 0

/-- The vacuum condition is imposed at every point, including boundary points. -/
def Vacuum (hg : SmoothMetric I g) : Prop := ∀ p : M, hg.ricciJet 0 p = 0

theorem vacuumOn_univ (hg : SmoothMetric I g) : hg.VacuumOn Set.univ ↔ hg.Vacuum := by
  simp [VacuumOn, Vacuum]

theorem VacuumOn.mono {hg : SmoothMetric I g} {D D' : Set M} (h : hg.VacuumOn D)
    (hsub : D' ⊆ D) : hg.VacuumOn D' := fun p hp => h p (hsub hp)

theorem ricciJet_eq (hg : SmoothMetric I g) (hatlas : HasChartExtensions I I (id : M → M))
    (hG : MetricRepresentative I g a p G U) (j : ℕ) :
    hg.ricciJet j p = ricciJetInChart I a G j p := by
  obtain ⟨_, hP⟩ := hg.representative_spec p
  obtain ⟨_, _, hF⟩ := hatlas p p a hP.source hG.source
  ext v
  simpa only [mfderiv_id] using! hF.ricciJet_map hP hG (mdifferentiable_id (I := I)) rfl
    (by intro z u v; rw [mfderiv_id]; rfl) j v

theorem scalar_eq (hg : SmoothMetric I g) (hatlas : HasChartExtensions I I (id : M → M))
    (hG : MetricRepresentative I g a p G U) :
    hg.scalar p = scalarCurvature G (extChartAt I a p) := by
  obtain ⟨_, hP⟩ := hg.representative_spec p
  obtain ⟨_, _, hF⟩ := hatlas p p a hP.source hG.source
  exact hF.scalar_map hP hG (mdifferentiable_id (I := I)) rfl
    (by intro z u v; rw [mfderiv_id]; rfl)

theorem ricciJet_map (hg : SmoothMetric I g) (hh : SmoothMetric J h)
    (hΦ : MDifferentiable I J Φ) (he : HasChartExtensions I J Φ)
    (hdim : finrank ℝ E = finrank ℝ F)
    (hiso : ∀ z u v, g z u v = h (Φ z) (mfderiv I J Φ z u) (mfderiv I J Φ z v))
    (j : ℕ) (p : M) (v : Fin (2 + j) → TangentSpace I p) :
    hg.ricciJet j p v = hh.ricciJet j (Φ p) (fun i => mfderiv I J Φ p (v i)) := by
  obtain ⟨_, hG⟩ := hg.representative_spec p
  obtain ⟨_, hH⟩ := hh.representative_spec (Φ p)
  obtain ⟨_, _, hF⟩ := he p p (Φ p) hG.source hH.source
  exact hF.ricciJet_map hG hH hΦ hdim hiso j v

theorem scalar_map (hg : SmoothMetric I g) (hh : SmoothMetric J h)
    (hΦ : MDifferentiable I J Φ) (he : HasChartExtensions I J Φ)
    (hdim : finrank ℝ E = finrank ℝ F)
    (hiso : ∀ z u v, g z u v = h (Φ z) (mfderiv I J Φ z u) (mfderiv I J Φ z v))
    (p : M) : hg.scalar p = hh.scalar (Φ p) := by
  obtain ⟨_, hG⟩ := hg.representative_spec p
  obtain ⟨_, hH⟩ := hh.representative_spec (Φ p)
  obtain ⟨_, _, hF⟩ := he p p (Φ p) hG.source hH.source
  exact hF.scalar_map hG hH hΦ hdim hiso

end SmoothMetric

end Curvature
