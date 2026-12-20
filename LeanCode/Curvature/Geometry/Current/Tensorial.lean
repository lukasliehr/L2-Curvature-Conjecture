import Curvature.Geometry.Current.Product
import Curvature.Geometry.Current.Scalar
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Fibrewise curvature in a normal frame

For a smooth connection the commutator in two normal frame directions is
linear over functions at the point. Expanding in a genuine smooth local frame
then gives a linear endomorphism of the fibre.
-/

open Filter Module Set IsManifold Bundle FiberBundle
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Current

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {V : M → Type*} [TopologicalSpace (TotalSpace A V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [FiberBundle A V] [VectorBundle ℝ A V] {p : M} {U : Set M}
    {X Y : ∀ q : M, TangentSpace I q} {s t : ∀ q, V q} {f : M → ℝ}
    {D : CovariantDerivative I A V}

/-- Smoothness of the connection on open domains in the bundle. -/
def SmoothConnection (D : CovariantDerivative I A V) : Prop :=
  ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn A ∞ D.toFun U

omit [IsManifold I ∞ M] [VectorBundle ℝ A V] in
theorem along_congr (D : CovariantDerivative I A V) (X : ∀ q : M, TangentSpace I q)
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, A)) (T% s) p)
    (ht : MDifferentiableAt I (I.prod 𝓘(ℝ, A)) (T% t) p)
    (he : ∀ᶠ q in 𝓝 p, s q = t q) : along D X s p = along D X t p :=
  DFunLike.congr_fun (D.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hs ht univ_mem he) (X p)

theorem second_congr (hd : SmoothConnection D) (ho : IsOpen U) (hp : p ∈ U)
    (hY : ContMDiffOn I I.tangent ∞ (T% Y) U)
    (hs : ContMDiffOn I (I.prod 𝓘(ℝ, A)) ∞ (T% s) U)
    (ht : ContMDiffOn I (I.prod 𝓘(ℝ, A)) ∞ (T% t) U)
    (he : ∀ q ∈ U, s q = t q) (X : ∀ q : M, TangentSpace I q) :
    along D X (along D Y s) p = along D X (along D Y t) p := by
  apply along_congr D X
    (((smooth_along D (hd U ho) hs hY).contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp))
    (((smooth_along D (hd U ho) ht hY).contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp))
  filter_upwards [ho.mem_nhds hp] with q hq
  exact along_congr D Y ((hs.contMDiffAt (ho.mem_nhds hq)).mdifferentiableAt (by simp))
    ((ht.contMDiffAt (ho.mem_nhds hq)).mdifferentiableAt (by simp))
    (eventually_of_mem (ho.mem_nhds hq) (fun r hr => he r hr))

theorem second_add (hd : SmoothConnection D) (ho : IsOpen U) (hp : p ∈ U)
    (hY : ContMDiffOn I I.tangent ∞ (T% Y) U)
    (hs : ContMDiffOn I (I.prod 𝓘(ℝ, A)) ∞ (T% s) U)
    (ht : ContMDiffOn I (I.prod 𝓘(ℝ, A)) ∞ (T% t) U)
    (X : ∀ q : M, TangentSpace I q) :
    along D X (along D Y (s + t)) p = along D X (along D Y s) p + along D X (along D Y t) p := by
  have H := ((smooth_along D (hd U ho) (hs.add_section ht) hY).contMDiffAt
    (ho.mem_nhds hp)).mdifferentiableAt (by simp)
  have h₁ := ((smooth_along D (hd U ho) hs hY).contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt
    (by simp)
  have h₂ := ((smooth_along D (hd U ho) ht hY).contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt
    (by simp)
  rw [← along_add D h₁ h₂]
  apply along_congr D X H (mdifferentiableAt_add_section h₁ h₂)
  filter_upwards [ho.mem_nhds hp] with q hq
  exact along_add D ((hs.contMDiffAt (ho.mem_nhds hq)).mdifferentiableAt (by simp))
    ((ht.contMDiffAt (ho.mem_nhds hq)).mdifferentiableAt (by simp)) Y

theorem second_smul (hd : SmoothConnection D) (ho : IsOpen U) (hp : p ∈ U)
    (hY : ContMDiffOn I I.tangent ∞ (T% Y) U)
    (hs : ContMDiffOn I (I.prod 𝓘(ℝ, A)) ∞ (T% s) U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (X : ∀ q : M, TangentSpace I q) :
    along D X (along D Y (f • s)) p =
      (f p • along D X (along D Y s) p + scalarAlong I X f p • along D Y s p) +
      (scalarAlong I Y f p • along D X s p + scalarAlong I X (scalarAlong I Y f) p • s p) := by
  have H := ((smooth_along D (hd U ho) (hf.smul_section hs) hY).contMDiffAt
    (ho.mem_nhds hp)).mdifferentiableAt (by simp)
  have h₁ := ((smooth_along D (hd U ho) hs hY).contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt
    (by simp)
  have h₂ := (hs.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp)
  have h₃ := (hf.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp)
  have h₄ := scalarAlong_mdiff (hf.contMDiffAt (ho.mem_nhds hp))
    (eventually_of_mem (ho.mem_nhds hp)
      (fun q hq => (hf.contMDiffAt (ho.mem_nhds hq)).mdifferentiableAt (by simp)))
    ((hY.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp))
  have he : ∀ᶠ q in 𝓝 p, along D Y (f • s) q =
      (f • along D Y s + scalarAlong I Y f • s) q := by
    filter_upwards [ho.mem_nhds hp] with q hq
    exact along_smul D ((hs.contMDiffAt (ho.mem_nhds hq)).mdifferentiableAt (by simp))
      ((hf.contMDiffAt (ho.mem_nhds hq)).mdifferentiableAt (by simp)) Y
  rw [along_congr D X H (mdifferentiableAt_add_section
    (h₃.smul_section h₁) (h₄.smul_section h₂)) he,
    along_add D (h₃.smul_section h₁) (h₄.smul_section h₂), along_smul D h₁ h₃,
    along_smul D h₂ h₄]
  rfl

variable [FiniteDimensional ℝ E] {g : BilinearField I M}

theorem commutator_smul (hg : SmoothMetric I g) (hd : SmoothConnection D)
    (ho : IsOpen U) (hp : p ∈ U) (hX : ContMDiffOn I I.tangent ∞ (T% X) U)
    (hY : ContMDiffOn I I.tangent ∞ (T% Y) U)
    (hx : hg.vectorDerivative X p = 0) (hy : hg.vectorDerivative Y p = 0)
    (hs : ContMDiffOn I (I.prod 𝓘(ℝ, A)) ∞ (T% s) U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) :
    commutator D X Y (f • s) p = f p • commutator D X Y s p := by
  have h := normal_commute hg ((hX.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp))
    ((hY.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp)) hx hy
    (hf.contMDiffAt (ho.mem_nhds hp)) (eventually_of_mem (ho.mem_nhds hp)
      (fun q hq => (hf.contMDiffAt (ho.mem_nhds hq)).mdifferentiableAt (by simp)))
  rw [commutator, commutator, second_smul hd ho hp hY hs hf X,
    second_smul hd ho hp hX hs hf Y, h, smul_sub]
  abel

omit [FiniteDimensional ℝ E] in
theorem commutator_sum {ι : Type*} [Fintype ι] (hd : SmoothConnection D)
    (ho : IsOpen U) (hp : p ∈ U) (hX : ContMDiffOn I I.tangent ∞ (T% X) U)
    (hY : ContMDiffOn I I.tangent ∞ (T% Y) U)
    (s : ι → ∀ q, V q) (hs : ∀ i, ContMDiffOn I (I.prod 𝓘(ℝ, A)) ∞ (T% (s i)) U) :
    commutator D X Y (fun q => ∑ i, s i q) p = ∑ i, commutator D X Y (s i) p := by
  classical
  generalize (Finset.univ : Finset ι) = S
  induction S using Finset.induction_on with
  | empty =>
    have hz (Y : ∀ q : M, TangentSpace I q) : along D Y 0 = 0 := by
      funext q
      simp only [along, D.zero, Pi.zero_apply, zero_apply]
    rw [Finset.sum_empty, show (fun q => ∑ i ∈ (∅ : Finset ι), s i q) = 0 from
      funext fun _ => Finset.sum_empty, commutator, hz, hz, hz, sub_self]
  | insert i S hi ih =>
    have hs' : ContMDiffOn I (I.prod 𝓘(ℝ, A)) ∞ (T% (fun q => ∑ j ∈ S, s j q)) U :=
      ContMDiffOn.sum_section (fun j _ => hs j)
    rw [show (fun q => ∑ j ∈ insert i S, s j q) = s i + (fun q => ∑ j ∈ S, s j q)
      from funext fun _ => Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    unfold commutator
    rw [second_add hd ho hp hY (hs i) hs', second_add hd ho hp hX (hs i) hs']
    abel

variable [FiniteDimensional ℝ A] [ContMDiffVectorBundle ∞ A V I]

/-- Curvature evaluated in two normal directions. The choice of bundle frame is
eliminated by `curvatureMap_apply`. -/
def curvatureMap (D : CovariantDerivative I A V) (X Y : ∀ q : M, TangentSpace I q)
    (p : M) : V p →ₗ[ℝ] V p :=
  let e := trivializationAt A V p
  let b := finBasis ℝ A
  ∑ i, (e.localFrame_coeff I b i p).smulRight (commutator D X Y (e.localFrame b i) p)

set_option maxHeartbeats 500000 in
theorem curvatureMap_apply (hg : SmoothMetric I g) (hd : SmoothConnection D)
    (ho : IsOpen U) (hp : p ∈ U) (hX : ContMDiffOn I I.tangent ∞ (T% X) U)
    (hY : ContMDiffOn I I.tangent ∞ (T% Y) U)
    (hx : hg.vectorDerivative X p = 0) (hy : hg.vectorDerivative Y p = 0)
    (hs : ContMDiffOn I (I.prod 𝓘(ℝ, A)) ∞ (T% s) U) :
    curvatureMap D X Y p (s p) = commutator D X Y s p := by
  let e := trivializationAt A V p
  let b := finBasis ℝ A
  let T := U ∩ e.baseSet
  have hT : IsOpen T := ho.inter e.open_baseSet
  have hpt : p ∈ T := ⟨hp, mem_baseSet_trivializationAt A V p⟩
  let v := e.localFrame b
  let a := fun i => (LinearMap.piApply (e.localFrame_coeff I b i)) s
  have hf := e.isLocalFrameOn_localFrame_baseSet I ∞ b
  have hv (i) : ContMDiffOn I (I.prod 𝓘(ℝ, A)) ∞ (T% (v i)) T :=
    (hf.contMDiffOn i).mono inter_subset_right
  have hs' := hs.mono (show T ⊆ U from inter_subset_left)
  have hX' := hX.mono (show T ⊆ U from inter_subset_left)
  have hY' := hY.mono (show T ⊆ U from inter_subset_left)
  have ha (i) : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (a i) T :=
    contMDiffOn_localFrame_coeff (e := e) b hT inter_subset_right hs' i
  let w := fun i => a i • v i
  have hw (i) : ContMDiffOn I (I.prod 𝓘(ℝ, A)) ∞ (T% (w i)) T :=
    (ha i).smul_section (hv i)
  have hw' : ContMDiffOn I (I.prod 𝓘(ℝ, A)) ∞ (T% (fun q => ∑ i, w i q)) T :=
    ContMDiffOn.sum_section (fun i _ => hw i)
  have he (q : M) (hq : q ∈ T) : s q = ∑ i, w i q := hf.coeff_sum_eq s hq.2
  have He : commutator D X Y s p = commutator D X Y (fun q => ∑ i, w i q) p := by
    unfold commutator
    rw [second_congr hd hT hpt hY' hs' hw' he, second_congr hd hT hpt hX' hs' hw' he]
  rw [He, commutator_sum hd hT hpt hX' hY' w hw]
  change LinearMap.applyₗ (R := ℝ) (M₂ := V p) (s p) (curvatureMap D X Y p) = _
  dsimp only [curvatureMap]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (commutator_smul hg hd hT hpt hX' hY' hx hy (hv i) (ha i)).symm

end Curvature.Current
