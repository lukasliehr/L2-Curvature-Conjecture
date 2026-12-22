import Curvature.Initial.EnergyComparison.Basic

/-!
# Ordered weak Hessian and velocity arrays

The Hessian list in the homogeneous realization is ordered by
successive differentiations. The tensor below puts the last such
derivative in the first covariant slot. This transposition preserves
the Cartesian square sum used in `st:active-inverse:selected:metric`.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real InnerProductSpace ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.EnergyComparison
open Parabolic.Graph (Field)
open Inversion (X G η n₁)
open FIO (Scalar)
open FIO.Spectral (Energy)
open FIO.Homogeneous (Dot Hessian Partials)
open Sobolev (L2Class axis Gradient HasWeakGradient HasWeakDeriv S₃)
open MetricCoefficients (One Two Gamma Gamma_mul scalarNorm oneNorm twoNorm)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

variable {g : Field}

section Bundle
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

omit [InnerProductSpace ℂ V] in
private theorem bundle_mem (Y : Fin 3 → L2Class 3 V) :
    MemLp (fun x => WithLp.toLp 2 (fun i => Y i x) : X → Gradient 3 V) 2 volume :=
  memLp_piLp_iff.mpr fun i => Lp.memLp (Y i)

def bundle (Y : Fin 3 → L2Class 3 V) := (bundle_mem Y).toLp _

omit [InnerProductSpace ℂ V] in
theorem bundle_ae (Y : Fin 3 → L2Class 3 V) (i : Fin 3) :
    (fun x => bundle Y x i) =ᵐ[volume] Y i := by
  filter_upwards [(bundle_mem Y).coeFn_toLp] with x hx
  exact congrArg (fun z : Gradient 3 V => z i) hx

theorem bundle_sq (Y : Fin 3 → L2Class 3 V) :
    ‖bundle Y‖ ^ 2 = ∑ i, ‖Y i‖ ^ 2 :=
  Sobolev.l2_gradient_norm_sq _ _ (fun i => (bundle_ae Y i).symm)

theorem bundle_weak {F : L2Class 3 V} {Y : Fin 3 → L2Class 3 V}
    (h : ∀ i, HasWeakDeriv volume ⊤ [axis i] F (Y i)) : Weak F (bundle Y) :=
  ⟨(h 0).source,fun i => (h i).congr .rfl (ae_restrict_of_ae (bundle_ae Y i).symm)⟩

end Bundle

def tensor (h : Fin 3 → Fin 3 → Scalar) : Tensors :=
  bundle fun i => bundle fun j => h j i

theorem tensor_ae (h : Fin 3 → Fin 3 → Scalar) (i j : Fin 3) :
    (fun x => tensor h x i j) =ᵐ[volume] h j i := by
  refine EventuallyEq.trans ?_ (bundle_ae (fun k => h k i) j)
  filter_upwards [bundle_ae (fun k => bundle fun l => h l k) i] with x hx
  exact congrArg (fun z : One => z j) hx

theorem tensor_sq (h : Fin 3 → Fin 3 → Scalar) :
    ‖tensor h‖ ^ 2 = ∑ j, ∑ i, ‖h j i‖ ^ 2 := by
  rw [tensor,bundle_sq]
  simp_rw [bundle_sq]
  exact Finset.sum_comm

private theorem combine {F Y : Covectors} {i : Fin 3}
    (h : ∀ j, HasWeakDeriv volume ⊤ [axis i] (fun x => F x j) (fun x => Y x j)) :
    HasWeakDeriv volume ⊤ [axis i] F Y := by
  have hf := ((Lp.memLp F).locallyIntegrable (by norm_num)).locallyIntegrableOn
    ((⊤ : TopologicalSpace.Opens X) : Set X)
  have hy := ((Lp.memLp Y).locallyIntegrable (by norm_num)).locallyIntegrableOn
    ((⊤ : TopologicalSpace.Opens X) : Set X)
  refine ⟨hf,hy,fun φ => ?_⟩
  apply PiLp.ext
  intro j
  let L : One →L[ℝ] ℂ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℂ) j
  have hl : ∀ a b : One, L a = L b → a j = b j := fun _ _ he => he
  apply hl
  rw [← L.integral_comp_comm (Sobolev.integrable_test_smul hy φ),map_smul,
    ← L.integral_comp_comm (Sobolev.integrable_test_smul hf (Sobolev.testD [axis i] φ))]
  simp only [map_smul]
  exact (h j).equation φ

theorem tensor_weak {v : Dot} {h : Fin 3 → Fin 3 → Scalar}
    (hh : Hessian v h) : Weak v.gradient (tensor h) := by
  unfold tensor
  apply bundle_weak
  intro i
  apply combine
  intro j
  exact ((FIO.Homogeneous.hessian_iff v h).mp hh j i).congr
    (ae_restrict_of_ae (FIO.Homogeneous.component_ae j v))
    (ae_restrict_of_ae (bundle_ae (fun k => h k i) j).symm)

theorem hessian_of_weak {v : Dot} {Y : Tensors} (hy : Weak v.gradient Y) :
    ∃ h, Hessian v h := by
  obtain ⟨W,hw,_⟩ := Sobolev.weak_gradient_components hy
  let proj (j : Fin 3) : One →L[ℝ] ℂ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℂ) j
  let H := fun j i => (proj j).compLp (W i)
  refine ⟨H,(FIO.Homogeneous.hessian_iff v H).mpr fun j i => ?_⟩
  exact ((hw i).postcomp (proj j)).congr
    (ae_restrict_of_ae (FIO.Homogeneous.component_ae j v).symm)
    (ae_restrict_of_ae (((proj j).coeFn_compLp (W i)).mono fun _ he => he.symm))

theorem D_finite_iff (z : Energy) :
    D z < ⊤ ↔ (∃ h, Hessian z.fst h) ∧ (∃ p, Partials z.snd p) := by
  rw [D,first,second,ENNReal.add_lt_top,cost_finite (fun _ => enorm_lt_top),
    cost_finite (fun _ => enorm_lt_top)]
  refine and_congr ⟨?_,?_⟩ ⟨?_,?_⟩
  · exact fun ⟨_,h⟩ => hessian_of_weak h
  · exact fun ⟨_,h⟩ => ⟨_,tensor_weak h⟩
  · rintro ⟨_,h⟩
    obtain ⟨p,hp,_⟩ := Sobolev.weak_gradient_components h
    exact ⟨p,hp⟩
  · exact fun ⟨_,h⟩ => ⟨_,bundle_weak h⟩

theorem D_eq (z : Energy) {h : Fin 3 → Fin 3 → Scalar} {p : Fin 3 → Scalar}
    (hh : Hessian z.fst h) (hp : Partials z.snd p) :
    D z = ENNReal.ofReal (√(∑ i, ∑ j, ‖h i j‖^2) + √(∑ i, ‖p i‖^2)) := by
  rw [D,second_eq (tensor_weak hh),first_eq (bundle_weak hp),← tensor_sq,← bundle_sq,
    Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _),
    ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),ofReal_norm,ofReal_norm]

end Curvature.Initial.EnergyComparison
