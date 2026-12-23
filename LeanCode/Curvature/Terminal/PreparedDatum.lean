import Curvature.Terminal.PreparedDatum.Low

/-!
# Coordinate and intrinsic sizes of the prepared datum

Lemma 131.21, `st:fd198-2:datum`. The physical pair `(g₀,k₀)` of every prepared input is initial
coordinate data on `ℝ³` with `Λ₀ = 2` in the identity chart, one-ended with end `|x| > 1`. All its
weighted sum norms and all intrinsic sizes `P_q` are finite and `‖D_xg₀‖₂ ≤ d`. The low intrinsic
sizes are at most `C_D d` for `d ≤ 1`. The constant `C_D` precedes the extension, the annulus, the
choices and the input.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Terminal

open Harmonic (X)
open Initial.Annulus (Parameters)
open Sobolev (classicalGradient)
open Strategy.NormalGraph (SpaceData)

namespace PreparedInput

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {P : InputChoices p} (D : PreparedInput P)

/-- Both weighted sum norms are finite at every order. -/
theorem weighted_finite (j : ℕ) :
    Elliptic.ReferenceChart.weighted j (-1/2) (fun x => D.g₀ x - 1) < ⊤ ∧
      Elliptic.ReferenceChart.weighted j (-3/2) D.k₀ < ⊤ := by
  obtain ⟨h₁,h₂⟩ := ENNReal.add_lt_top.mp (D.weightedSize_finite j)
  have hm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {i k : ℕ} (hik : i ≤ k) (δ : ℝ)
      (F : X → E) : Elliptic.ReferenceChart.weighted i δ F ≤
        Elliptic.ReferenceChart.weighted k δ F := by
    let ι : Weighted.JetIndex i ↪ Weighted.JetIndex k :=
      ⟨fun α => ⟨α.val,Weighted.mem_indices.mpr ((Weighted.mem_indices.mp α.property).trans hik)⟩,
        fun α β h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
    rw [Elliptic.ReferenceChart.weighted_eq,Elliptic.ReferenceChart.weighted_eq]
    refine le_trans (le_of_eq ?_)
      (Finset.sum_le_sum_of_subset (Finset.subset_univ (Finset.univ.map ι)))
    rw [Finset.sum_map]
    rfl
  exact ⟨(hm (Nat.le_add_right j 2) _ _).trans_lt h₁,(hm (Nat.le_add_right j 1) _ _).trans_lt h₂⟩

/-- The end `|x| > 1` with the identity chart. -/
theorem exterior_end : ∃ e : EndChart D.space.datum.M,
    e.core = closedBall (0:X) 1 ∧ (∀ x : X, e.chart x = x) ∧ D.space.datum.Decays e ∧
      Harmonic.Comparison D.space.datum.g e.chart 2 :=
  ⟨D.coordinates.endChart,rfl,fun _ => rfl,D.coordinates.endChart_decays,
    D.coordinates.endChart_comparison⟩

end PreparedInput

/-- The pullback by the identity chart does not change a field of forms. -/
theorem induced_refl (B : BilinearField 𝓘(ℝ,X) X) :
    inducedField 𝓘(ℝ,X) 𝓘(ℝ,X) (Diffeomorph.refl 𝓘(ℝ,X) X ∞).symm B = B := by
  funext y
  ext v w
  rw [inducedField_apply]
  change B y (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) id y v) (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) id y w) = _
  rw [mfderiv_id]
  rfl

/-- **Lemma** `st:fd198-2:datum`. The constant `C_D` is absolute. -/
theorem prepared_datum : ∃ C_D : ℝ, 1 ≤ C_D ∧ ∀ {c : Extension.Classical.Choices}
    {A : Extension.Classical.Setup c} {p : Parameters A} {P : InputChoices p}
    (D : PreparedInput P),
      (ContDiff ℝ ∞ D.g₀ ∧ ContDiff ℝ ∞ D.k₀ ∧
        components D.metric = D.g₀ ∧ components D.second = D.k₀) ∧
      (∃ C : InitialCoordinates D.space.datum 2, (∀ x : X, C.x x = x) ∧
        C.g = D.metric ∧ C.k = D.second) ∧
      (D.space.datum.AsymptoticallyFlat ∧ ∃ e : EndChart D.space.datum.M,
        e.core = closedBall (0:X) 1 ∧ (∀ x : X, e.chart x = x) ∧ D.space.datum.Decays e ∧
          Harmonic.Comparison D.space.datum.g e.chart 2) ∧
      (∀ j, Elliptic.ReferenceChart.weighted j (-1/2) (fun x => D.g₀ x - 1) < ⊤ ∧
        Elliptic.ReferenceChart.weighted j (-3/2) D.k₀ < ⊤) ∧
      (∀ q, D.space.datum.P q < ⊤) ∧
      eLpNorm (classicalGradient D.g₀) 2 volume ≤ ENNReal.ofReal D.d ∧
      (D.d ≤ 1 →
        D.space.metric.tensorL2 D.space.metric.curvatureTensor +
          D.space.metric.tensorL2 (Tensor.ofFormField D.second) +
          D.space.metric.tensorL2 (Tensor.covariantDerivative Initial.basis
            D.space.metric.toSmoothMetric (Tensor.ofFormField D.second)) ≤
          ENNReal.ofReal (C_D * D.d)) := by
  obtain ⟨C,hC,h⟩ := PreparedInput.low_sizes
  refine ⟨C,hC,fun D => ⟨⟨D.fields.1.1,D.fields.1.2.1,D.components_eq⟩,
    ⟨D.coordinates,fun _ => rfl,induced_refl D.metric,induced_refl D.second⟩,
    ⟨D.coordinates.asymptoticallyFlat,D.exterior_end⟩,
    D.weighted_finite,D.intrinsic_finite,D.gradient_le,h D⟩⟩

end Curvature.Terminal
