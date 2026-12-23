import Curvature.Geometry.TimeCut.Metric
import Curvature.Introduction.CauchyRestriction
import Curvature.Terminal.Carrier.Charts

/-!
# The transported metric and clock

For `cont:copy`. The metric on the new carrier is the pullback. The
gradient, lapse, normal and vacuum condition are natural at every point,
including the boundary. Causal curves correspond with their inextendible ends.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Topology Manifold
noncomputable section

namespace Curvature.Terminal.Carrier

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} (e : N ≃ M)
    [FiniteDimensional ℝ E]

/-- The metric on the new carrier. -/
def metric (g : BilinearField I M) : BilinearField I (Copy e) := inducedField I I (back e) g

theorem metric_apply (g : BilinearField I M) (p : Copy e) (u v : TangentSpace I p) :
    metric e g p u v = g (back e p) (mfderiv I I (back e) p u) (mfderiv I I (back e) p v) := rfl

variable [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}

theorem symm_metric : inducedField I I (back e).symm (metric e g) = g := by
  funext p
  have hc : HasMFDerivAt I I (back e ∘ (back e).symm) p
      ((mfderiv I I (back e) ((back e).symm p)).comp (mfderiv I I (back e).symm p)) :=
    ((back_smooth e).mdifferentiable (by simp) _).hasMFDerivAt.comp p
      ((symm_smooth e).mdifferentiable (by simp) p).hasMFDerivAt
  have hi : back e ∘ (back e).symm = id := funext fun q => back_apply_symm e q
  rw [hi] at hc
  have hd := hc.mfderiv.symm.trans mfderiv_id
  ext u v
  rw [inducedField_apply,metric_apply]
  have hv (w : TangentSpace I p) : mfderiv I I (back e) ((back e).symm p)
      (mfderiv I I (back e).symm p w) = w := DFunLike.congr_fun hd w
  erw [hv u,hv v]
  rw [back_apply_symm]

section Smooth

variable (hg : IsLorentzian I g) (h : HasChartExtensions I I (id : M → M))

include hg h

theorem metric_smooth : SmoothMetric I (metric e g) := by
  apply smooth_inducedField hg.toSmoothMetric ((back_smooth e).mdifferentiable (by simp))
    (extensions e h)
  intro p v w he
  apply (invertible e p).injective
  apply hg.nondegenerate
  apply ContinuousLinearMap.ext
  intro z
  obtain ⟨u,rfl⟩ := (invertible (I := I) e p).surjective z
  exact DFunLike.congr_fun he u

theorem lorentzian : IsLorentzian I (metric e g) := by
  refine ⟨metric_smooth e hg h,hg.dim,fun p => ?_⟩
  obtain ⟨L,hL⟩ := invertible (I := I) e p
  obtain ⟨b,hb⟩ := hg.frame (back e p)
  refine ⟨b.map L.symm.toLinearEquiv,fun i j => ?_⟩
  rw [ContinuousLinearMap.toBilinForm_apply,metric_apply,← hL,Basis.map_apply,Basis.map_apply]
  change g (back e p) (L (L.symm (b i))) (L (L.symm (b j))) = _
  rw [L.apply_symm_apply,L.apply_symm_apply,← ContinuousLinearMap.toBilinForm_apply,hb]

variable (ht : ContMDiff I 𝓘(ℝ,ℝ) 1 t)
include ht

theorem gradient_map (p : Copy e) :
    mfderiv I I (back e) p (Curvature.gradient I (metric e g) (t ∘ back e) p) =
      Curvature.gradient I g t (back e p) := by
  apply hg.nondegenerate
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨v,rfl⟩ := (invertible (I := I) e p).surjective w
  rw [← metric_apply,(metric_smooth e hg h).gradient_pairing,hg.gradient_pairing]
  exact mfderiv_comp_apply p (ht.mdifferentiable one_ne_zero (back e p))
    ((back_smooth e).mdifferentiable (by simp) p) v

theorem clockSquare_map (p : Copy e) :
    clockSquare I (metric e g) (t ∘ back e) p = clockSquare I g t (back e p) := by
  rw [clockSquare,clockSquare,metric_apply,gradient_map e hg h ht]

theorem lapse_map (p : Copy e) :
    lapse I (metric e g) (t ∘ back e) p = lapse I g t (back e p) := by
  rw [lapse,lapse,clockSquare_map e hg h ht]

theorem normal_map (p : Copy e) :
    mfderiv I I (back e) p (normal I (metric e g) (t ∘ back e) p) = normal I g t (back e p) := by
  rw [normal,normal,map_smul,lapse_map e hg h ht,gradient_map e hg h ht]

theorem normalVelocity_map (p : Copy e) :
    mfderiv I I (back e) p (normalVelocity I (metric e g) (t ∘ back e) p) =
      normalVelocity I g t (back e p) := by
  rw [normalVelocity,normalVelocity,map_smul,lapse_map e hg h ht,normal_map e hg h ht]

end Smooth

theorem vacuum (hg : IsLorentzian I g) (h : HasChartExtensions I I (id : M → M))
    (hs : SmoothMetric I (metric e g)) (hv : hg.toSmoothMetric.Vacuum) : hs.Vacuum := by
  intro p
  ext v
  rw [hs.ricciJet_map hg.toSmoothMetric ((back_smooth e).mdifferentiable (by simp))
    (extensions e h) rfl (metric_apply e g),hv]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem inextendible {D : Time.Domain} {γ : ℝ → Copy e}
    (hc : Causal.Inextendible (I.boundary (Copy e)) D γ) :
    Causal.Inextendible (I.boundary M) D (back e ∘ γ) := by
  have hlim {f : Filter D} {p : M} (hl : Tendsto (fun u : D => (back e ∘ γ) u.val) f (𝓝 p)) :
      ∃ q : Copy e, Tendsto (fun u : D => γ u.val) f (𝓝 q) := by
    refine ⟨(back e).symm p,(back e).isEmbedding.tendsto_nhds_iff.mpr ?_⟩
    rw [back_apply_symm]
    exact hl
  constructor
  · rcases hc.lower with ⟨x,hx,hb⟩ | hn
    · exact .inl ⟨x,hx,(boundary_iff e _).mp hb⟩
    · exact .inr fun ⟨p,hp⟩ => hn (hlim hp)
  · rcases hc.upper with ⟨x,hx,hb⟩ | hn
    · exact .inl ⟨x,hx,(boundary_iff e _).mp hb⟩
    · exact .inr fun ⟨p,hp⟩ => hn (hlim hp)

/-- Cauchy levels of the original clock are Cauchy levels of the copy. -/
theorem cauchy (hg : IsLorentzian I g) (h : HasChartExtensions I I (id : M → M))
    (ht : ContMDiff I 𝓘(ℝ,ℝ) 1 t) {s : ℝ}
    (hc : Causal.Cauchy I g (normal I g t) (I.boundary M) t s) :
    Causal.Cauchy I (metric e g) (normal I (metric e g) (t ∘ back e)) (I.boundary (Copy e))
      (t ∘ back e) s := by
  have hs : ContMDiff I I 1 (back e : Copy e → M) := (back_smooth e).of_le (by simp)
  have hn := normal_map e hg h ht
  intro D γ hγ
  refine hc D (back e ∘ γ) (hγ.imp (fun hf => ⟨hf.1.map hs (metric_apply e g) hn,
    inextendible e hf.2⟩) fun hp => ⟨hp.1.map hs (metric_apply e g) fun q => ?_,
      inextendible e hp.2⟩)
  rw [Pi.neg_apply,Pi.neg_apply,map_neg,hn]

end Curvature.Terminal.Carrier
