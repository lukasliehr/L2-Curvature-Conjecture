import Curvature.Initial.Structure.Commutator
import Curvature.Initial.Structure.Reduction.Leaf

/-!
# The restricted covariant derivative

Lemma 53.5 (`st:x3-067:leaf-commutators`).
The transport deformation tensor vanishes on both normal
slots. The normal terms in the connection formula disappear.
-/

open Filter Module Set IsManifold Manifold VectorField
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Initial.LocalLevels.Data

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)
    {p : M} {X : TangentField V M}

local notation "I" => 𝓘(ℝ,V)
local notation "J" => 𝓘(ℝ,Plane)
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

private theorem pair_B {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Type*} [TopologicalSpace P] [ChartedSpace E P]
    [IsManifold 𝓘(ℝ,E) ∞ P] (B : BilinearField 𝓘(ℝ,E) P)
    (q : P) (v w : TangentSpace 𝓘(ℝ,E) q) :
    twoSlots (Tensor.ofFormField B) q v w = B q v w := by
  letI := tangent_finite 𝓘(ℝ,E) q
  rw [twoSlots,Optical.bilinear_apply,Optical.value,Tensor.ofFormField,Tensor.ofBilinear_apply]
  rfl

variable {W : Set M} {Y K : TangentField V M} {T : Tensor.Field V M 0 2}

private theorem derivative_form (hg : IsRiemannian 𝓘(ℝ,V) g) (ho : IsOpen W) (hp : p ∈ W)
    (hT : Tensor.RegularOn (finBasis ℝ V) ∞ T W) (hY : SmoothOn Y W) (hZ : SmoothOn K W)
    (v : TangentSpace I p) :
    Tensor.evaluate Fin.elim0 ![v,Y p,K p]
        (Tensor.covariantDerivative (finBasis ℝ V) hg.toSmoothMetric T p) =
      mvfderiv I (fun q => twoSlots T q (Y q) (K q)) p v -
        twoSlots T p (hg.vectorDerivative Y p v) (K p) -
        twoSlots T p (Y p) (hg.vectorDerivative K p v) := by
  letI := tangent_finite I p
  obtain ⟨X,_,rfl⟩ := prescribed p v
  let B : Fin 2 → TangentField V M := ![Y,K]
  have hb (i) : SmoothOn (B i) W := by fin_cases i; exact hY; exact hZ
  have he : ![Y p,K p] = fun i => B i p := by
    funext i
    fin_cases i <;> rfl
  have h0 :
      Tensor.evaluate Fin.elim0 ![X p,Y p,K p]
        (Tensor.covariantDerivative (finBasis ℝ V) hg.toSmoothMetric T p) =
      Optical.value (Tensor.covAlong (finBasis ℝ V) hg.toSmoothMetric X T p)
        ![Y p,K p] := by
    rw [Tensor.covAlong,← Tensor.covariantDerivative_insert,Optical.value_insert]
    rfl
  rw [h0,he,Optical.covAlong_value hg.toSmoothMetric ho hp hT X hb,
    Fin.sum_univ_two,← sub_sub]
  simp only [twoSlots_value,Function.update_self,Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  rfl

theorem restrict_B_regular (s : ℝ)
    (hb : Tensor.RegularOn (finBasis ℝ V) ∞ (Tensor.ofFormField D.B) U) :
    letI := (D.embedded s).charted
    letI := (D.embedded s).manifold
    Tensor.RegularOn (finBasis ℝ Plane) ∞ (Tensor.ofFormField (D.restrict s D.B)) univ := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  apply Optical.regular_of_values _ isOpen_univ
  intro W ho _ Y hY x hx
  obtain ⟨O,X,hO,hm,hu,hX,he⟩ := D.extend_test s x _ ho hx (Y 0) (hY 0)
  obtain ⟨P,Z,hP,hp,hv,hZ,hz⟩ := D.extend_test s x _ ho hx (Y 1) (hY 1)
  have hc := ((smooth_test_pair (hO.inter hP) (Optical.regular_mono hb
    (inter_subset_left.trans hu)) (hX.mono inter_subset_left) (hZ.mono inter_subset_right)
    ).contMDiffAt ((hO.inter hP).mem_nhds ⟨hm,hp⟩))
  apply ContMDiffAt.contMDiffWithinAt
  refine (hc.comp x ((D.embedded s).inclusion_smooth x)).congr_of_eventuallyEq ?_
  filter_upwards [he,hz] with y hy hy'
  rw [twoSlots_value,pair_B,D.restrict_apply,hy,hy',Function.comp_apply,pair_B]

/-- On three tangent arguments the derivative of the restricted form
agrees with the ambient derivative because the normal slots vanish. -/
theorem derivative_B (s : ℝ) (x : level U u s)
    (hb : Tensor.RegularOn (finBasis ℝ V) ∞ (Tensor.ofFormField D.B) U) :
    letI := (D.embedded s).charted
    letI := (D.embedded s).manifold
    ∀ a b c : TangentSpace J x,
    Tensor.evaluate Fin.elim0 ![a,b,c] (Tensor.covariantDerivative (finBasis ℝ Plane)
      (D.riemannian s).toSmoothMetric (Tensor.ofFormField (D.restrict s D.B)) x) =
    Tensor.evaluate Fin.elim0 ![D.incl s x a,D.incl s x b,D.incl s x c]
      (Tensor.covariantDerivative (finBasis ℝ V) D.metric.toSmoothMetric (Tensor.ofFormField D.B)
        x.val) := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  intro a b c
  obtain ⟨Y,hY,rfl⟩ := prescribed x b
  obtain ⟨Z,hZ,rfl⟩ := prescribed x c
  let W := (chartAt Plane x).source
  have hw := (chartAt Plane x).open_source
  have hx := mem_chart_source Plane x
  obtain ⟨O,X,hO,hm,hu,hX,he⟩ := D.extend_test s x _ hw hx Y hY
  obtain ⟨P,L,hP,hp,hv,hL,hz⟩ := D.extend_test s x _ hw hx Z hZ
  have ht := Optical.regular_mono hb (show O ∩ P ⊆ U from inter_subset_left.trans hu)
  have ho := hO.inter hP
  have hm' : x.val ∈ O ∩ P := ⟨hm,hp⟩
  have hc := ((smooth_test_pair ho ht (hX.mono inter_subset_left)
    (hL.mono inter_subset_right)).contMDiffAt (ho.mem_nhds hm')).mdifferentiableAt (by simp)
  have heq : (fun y => twoSlots (Tensor.ofFormField (D.restrict s D.B)) y (Y y) (Z y))
      =ᶠ[𝓝 x] (fun p => twoSlots (Tensor.ofFormField D.B) p (X p) (L p)) ∘ Subtype.val := by
    filter_upwards [he,hz] with y hy hy'
    rw [pair_B,D.restrict_apply,hy,hy',Function.comp_apply,pair_B]
  have hd := heq.mfderiv_eq («I» := J) (I' := 𝓘(ℝ,ℝ))
  rw [mfderiv_comp _ hc ((D.embedded s).inclusion_smooth.mdifferentiable (by simp) x)] at hd
  have hy := D.tangent_extension s x Y (hY.contMDiffAt (hw.mem_nhds hx)) X
    ((hX.contMDiffAt (hO.mem_nhds hm)).mdifferentiableAt (by simp)) he (a)
  have hl := D.tangent_extension s x Z (hZ.contMDiffAt (hw.mem_nhds hx)) L
    ((hL.contMDiffAt (hP.mem_nhds hp)).mdifferentiableAt (by simp)) hz (a)
  rw [derivative_form (D.riemannian s) hw hx (Optical.regular_mono
    (D.restrict_B_regular s hb) (subset_univ _)) hY hZ,
    he.self_of_nhds,hz.self_of_nhds,derivative_form D.metric ho hm' ht
      (hX.mono inter_subset_left) (hL.mono inter_subset_right),hy,hl]
  rw [show mvfderiv J (fun y => twoSlots (Tensor.ofFormField (D.restrict s D.B)) y (Y y) (Z y)) x a =
    mvfderiv I (fun p => twoSlots (Tensor.ofFormField D.B) p (X p) (L p)) x.val (D.incl s x a)
    from DFunLike.congr_fun hd a]
  simp only [pair_B,D.restrict_apply,← he.self_of_nhds,← hz.self_of_nhds]
  simp only [D.B_apply,map_sub,sub_apply,map_smul,smul_apply,D.theta_normal_left x.property.1,
    D.theta_normal_right x.property.1,mul_zero,smul_zero,sub_zero]

end Curvature.Initial.LocalLevels.Data
