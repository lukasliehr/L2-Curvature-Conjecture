import Curvature.Coulomb.InitialFrame.Window
import Curvature.Restart.Assemble
import Curvature.Terminal.Entry.InitialAtlas
import Curvature.Terminal.Entry.Result
import Curvature.Terminal.InitialEnd
import Curvature.Terminal.PreparedDatum

/-!
# The common development and its coefficient record

Step 1 of the proof of Theorem `st:a20-reference-buffer:main`. The Ricci trace sums three entries of
the curvature, so `‖Ric(g₀)‖₂ ≤ √3 ‖Riem(g₀)‖₂ ≤ 1/2` for a prepared input of small size. The end
chart of the datum gives one fixed atlas, and the common development exists on a closed interval of
times with bounds of every order on all leaves. The coefficient lemma at the initial cut gives a
coefficient record on `[0,p]` with the comparison constant 4 and the slice constants `C_{S,i}`, 1.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Terminal.ReferenceBuffer

open DivCurl (blockNorm spatialNorm)
open Harmonic (X)
open Initial.Annulus (Parameters)
open Propagation (CutDevelopment)
open Weighted (exterior)

local notation "S₃" => 𝓘(ℝ,X)

universe u

/-! ### The Ricci tensor of the initial metric -/

/-- The trace of a curvature array over one pair of slots, with three equal coefficients. -/
theorem ricci_trace_le (R : FourArray Spatial) :
    blockNorm (spatialRicci R) ≤ √3 * spatialNorm R := by
  unfold blockNorm spatialNorm
  rw [← Real.sqrt_mul (by norm_num)]
  refine Real.sqrt_le_sqrt ?_
  have h (j l : Spatial) : (∑ i, R i j i l) ^ 2 ≤ 3 * ∑ i, R i j i l ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Spatial => (1:ℝ))
      fun i => R i j i l
    simpa using this
  calc ∑ j, ∑ l, spatialRicci R j l ^ 2 ≤ ∑ j, ∑ l, 3 * ∑ i, R i j i l ^ 2 :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => h j l
    _ = 3 * ∑ i, ∑ j, ∑ l, R i j i l ^ 2 := by
        simp only [← Finset.mul_sum]
        rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm (f := fun l i => R i j i l ^ 2),
          Finset.sum_comm (f := fun j i => ∑ l, R i j i l ^ 2)]
    _ ≤ 3 * ∑ i, ∑ j, ∑ k, ∑ l, R i j k l ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          ?_) (by norm_num)
        exact Finset.single_le_sum (f := fun k => ∑ l, R i j k l ^ 2)
          (fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg _) (Finset.mem_univ i)

section Ricci

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold S₃ ∞ M]
    {g : BilinearField S₃ M} (hg : IsRiemannian S₃ g)
include hg

/-- The Ricci tensor is bounded by the curvature. -/
theorem ricci_le_riemann (p : M) :
    hg.tensorNorm (Harmonic.ricci hg p) ≤ √3 * hg.tensorNorm (hg.curvatureTensor p) := by
  letI := tangent_finite S₃ p
  have hd : finrank ℝ X = 3 := finrank_euclideanSpace_fin
  obtain ⟨b⟩ := DivCurl.frame_nonempty hg hd p
  have h₁ : hg.tensorNorm (hg.curvatureTensor p) = spatialNorm (DivCurl.curvature hg b) := by
    rw [DivCurl.tensorNorm_components hg b hg.curvatureTensor,DivCurl.arrayNorm,
      Fintype.sum_prod_type,Fintype.sum_subsingleton _ Fin.elim0]
    simp only [DivCurl.sum_tuples_succ,Fintype.sum_subsingleton _ Fin.elim0]
    unfold spatialNorm
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_)
    rw [Tensor.components_eq_evaluate,SmoothMetric.curvatureTensor_apply]
    rfl
  have h₂ : hg.tensorNorm (hg.ricciJetTensor 0 p) = blockNorm (DivCurl.ricci hg b) := by
    rw [DivCurl.tensorNorm_components hg b (hg.ricciJetTensor 0),DivCurl.arrayNorm,
      Fintype.sum_prod_type,Fintype.sum_subsingleton _ Fin.elim0]
    simp only [Nat.add_zero,DivCurl.sum_tuples_succ,Fintype.sum_subsingleton _ Fin.elim0]
    unfold blockNorm
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    rw [Tensor.components_eq_evaluate,← Tensor.covariant_apply,SmoothMetric.ricciJetTensor,
      LinearEquiv.apply_symm_apply]
    have he : (b.val ∘ (Fin.cons i (Fin.cons j (Fin.elim0 : Fin 0 → Fin 3)) : Fin 2 → Fin 3)) =
        ![b.val i,b.val j] := by
      funext a
      fin_cases a <;> rfl
    exact congrArg (fun v => (hg.ricciJet 0 p v)^2) he
  change hg.tensorNorm (hg.ricciJetTensor 0 p) ≤ _
  rw [h₁,h₂,(DivCurl.traces hg b).1]
  exact ricci_trace_le _

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- The same bound in `L²` with the Riemannian volume. -/
theorem ricci_size_le : Harmonic.ricciSize hg univ ≤
    ENNReal.ofReal √3 * hg.tensorL2 hg.curvatureTensor := by
  rw [Harmonic.ricciSize,Measure.restrict_univ]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun p => ?_) 2
  have h (T : ℝ) (hT : 0 ≤ T) : ‖T‖ = T := Real.norm_of_nonneg hT
  rw [h (hg.tensorNorm (Harmonic.ricci hg p)) (Real.sqrt_nonneg _),
    h (hg.tensorNorm (hg.curvatureTensor p)) (Real.sqrt_nonneg _)]
  exact ricci_le_riemann hg p

end Ricci

/-- The trace estimate for a prepared input whose size is small for the constant `C_D` of the datum
lemma. -/
theorem prepared_ricci {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Parameters A} {P : InputChoices p} (D : PreparedInput P) {C_D : ℝ} (hC : 1 ≤ C_D)
    (h : D.space.metric.tensorL2 D.space.metric.curvatureTensor ≤ ENNReal.ofReal (C_D * D.d))
    (hd : D.d ≤ 1/(2*√3*C_D)) : Coulomb.IsRicci D.space.metric (1/2) := by
  have h₃ : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hC₀ : 0 < C_D := zero_lt_one.trans_le hC
  refine (ricci_size_le D.space.metric).trans ((mul_le_mul_right h _).trans ?_)
  rw [← ENNReal.ofReal_mul h₃.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have := (le_div_iff₀ (by positivity)).mp hd
  linarith

/-! ### The common development -/

section Supply

variable {D : MaximalData.{u}}

/-- The end of a datum in initial coordinates gives one fixed atlas, and the common development with
this singleton family exists on a closed interval with bounds of every order on all leaves. -/
theorem common_realized {Λ₀ : ℝ} (C : InitialCoordinates D Λ₀) :
    ∃ (b : ℝ) (H : ℕ → ℝ), 0 < b ∧ (∀ q, 0 < H q) ∧ Restart.Realized D b H := by
  have h₂ : exterior (1+1) ≤ exterior 1 := Weighted.exterior_anti (by norm_num)
  let ι := LinearIsometryEquiv.refl ℝ
  obtain ⟨hn,N,L,Λ,M,B,P,-,-,hP⟩ := Entry.initial_input (x := C.endChart.chart) (s₀ := 1)
    C.endChart.compact le_rfl C.endChart.atlas C.endChart.source C.endChart.target C.bounds.one_le
    (fun y hy v => by
      rw [Harmonic.metric_quadratic]
      exact C.endChart_comparison y (C.endChart.target.ge hy) v)
    (by
      rw [WaveAtlas.deviation_eq]
      exact C.endChart_decays.1.restrict h₂)
    (by
      rw [WaveAtlas.array_eq]
      exact C.endChart_decays.2.restrict h₂)
    (fun q => by
      obtain ⟨⟨h₃,-⟩,h₄,-⟩ := C.endChart_norms q
      rw [WaveAtlas.derivative,WaveAtlas.array_eq,WaveAtlas.array_eq]
      exact ⟨⟨h₃.1.restrict h₂,(InitialEnd.unweighted_restrict (ι _) h₃.1 h₂).1.trans_lt h₃.2⟩,
        ⟨h₄.1.restrict h₂,(InitialEnd.unweighted_restrict (ι _) h₄.1 h₂).1.trans_lt h₄.2⟩⟩)
    PUnit.{1}
  letI := hn
  obtain ⟨a,H,h⟩ := Restart.common_on_atlas L P.toSeed P.size
  obtain ⟨ha,hH,-,hr⟩ := h B P.higher
  exact ⟨a B/2,H B,half_pos ha,hH,hP ⟨⟩ ▸ hr P ⟨⟩⟩

/-- The metric of the initial leaf in the coordinates x is that of the datum, and the leaf has the
same Ricci norm. -/
theorem initial_leaf {Λ₀ : ℝ} (C : InitialCoordinates D Λ₀) {E L M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace L] [TopologicalSpace M]
    [ChartedSpace L M] {I : ModelWithCorners ℝ E L} [IsManifold I ∞ M] [T2Space M]
    [SecondCountableTopology M] {J : Time.Forward} {h : BilinearField I M} {t : M → ℝ}
    {ι : D.M → M} {F : ℝ × D.M → M} [∀ s : J, ChartedSpace X (Temporal.Leaf J.toDomain t s)]
    [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Temporal.Leaf J.toDomain t s)] (d : Development D I J h t ι F) :
    LowReference.chartMetric d C.x 0 = C.g ∧ ∀ {K : ℝ}, Coulomb.IsRicci D.metric K →
      Coulomb.IsRicci (d.datum ⟨0,J.zero⟩).metric K := by
  refine ⟨congrArg (inducedField S₃ S₃ C.x.symm) d.initial_metric,fun hK => ?_⟩
  let e : Diffeomorph S₃ S₃ (d.datum ⟨0,J.zero⟩).M D.M ∞ := d.initialMap.symm
  have he : inducedField S₃ S₃ e D.g = (d.datum ⟨0,J.zero⟩).g := by
    rw [← d.initial_pullback.1]
    exact Entry.induced_symm d.initialMap _
  exact BufferWindow.ricci_pull e (d.datum ⟨0,J.zero⟩).metric D.metric he hK

/-- The common development of a datum in initial coordinates with the comparison constant two and
the Ricci norm at most `1/2` has a coefficient record on some interval `[0,p]`, `0 < p ≤ 1`, with
the comparison constant four and the slice constants `C_{S,i} = (4/√3)4^{3/2}` and one. -/
theorem supplied_record (C : InitialCoordinates D 2) (hr : Coulomb.IsRicci D.metric (1/2)) :
    ∃ (b : ℝ) (Y : CutDevelopment.{u,u} D b) (p : ℝ) (w : WindowConstants), 0 < p ∧ p ≤ b ∧
      w.Λ = 4 ∧ w.C_S = Coulomb.InitialFrame.sobolevConstant ∧ w.K = 1 ∧
      CoefficientWindow C Y.dev 0 p w := by
  obtain ⟨b,H,hb,hH,Y,-,-,hY⟩ := common_realized C
  obtain ⟨r,hr₀,hr₁,w,hw₁,hw₂,hw₃,W,-⟩ := Entry.coefficients C Y.dev Y.clock Y.admissible (b := 0)
    (c := b) (K₀ := H 0) (l := 2) (K := 1/2) (B := H)
    (fun s hs => Y.carrier.ge (Ico_subset_Icc_self hs)) (hH 0).le (fun q => (hH q).le)
    (fun s _ => (Entry.leaf_sup Y.dev s).trans_le (le_self_add.trans (hY s 0)))
    (fun s _ q => le_add_self.trans (hY s q)) ⟨le_rfl,hb⟩ one_le_two (by norm_num) (fun s hs => by
      have h₀ : s.val = 0 := hs.elim id fun h => absurd (Y.J.nonneg s.property) (not_le.mpr h)
      obtain rfl : s = ⟨0,Y.J.zero⟩ := Subtype.ext h₀
      obtain ⟨h₁,h₂⟩ := initial_leaf C Y.dev
      exact ⟨h₁ ▸ C.bounds.comparable,h₂ hr⟩)
  have hr₂ := hr₁.trans (min_le_left _ _)
  rw [zero_add] at W
  refine ⟨b,Y,r,w,hr₀,by linarith,by rw [hw₁]; norm_num,?_,by rw [hw₃]; norm_num,W⟩
  rw [hw₂,Coulomb.InitialFrame.sobolevConstant]
  norm_num

end Supply

end Curvature.Terminal.ReferenceBuffer
