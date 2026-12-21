import Curvature.Graph.FirstJets.Pullback

/-!
# The full path differential and its inverse

The derivative is between a product model and Euclidean four-space.
The spatial component uses the joint differential supplied by the
collar. The reverse spatial flow gives the actual inverse.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator Real
noncomputable section

namespace Curvature.Graph.FirstJets
open Sobolev (axis)
open Einstein (point spacetime spacePart Sym Mat admissible)
open RicciCoordinates (form)

open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
open Einstein.Iteration (openSlab isOpen_openSlab)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R Λ M : ℝ} {N₀ : ℕ} {L : Layout Y r R N₀}
    {A : Type*} {B : ℕ → ℝ} {P₀ : Input L A Λ M B} {Z : Plan L Λ M}
    (O : Output Z P₀) (α : A) (i : Strip.Index Z) {t : ℝ} {x : X} {p : Slope}

open Einstein.NormalFlow (box)

theorem path_derivative (ht : t ∈ Strip.times Z) (x : X) (v : Param) :
    fderiv ℝ (Strip.path O α i) (t,x) v =
      point v.1 (fderiv ℝ (Strip.spatial O α i) (t,x) v) := by
  have ho : IsOpen (box Z.c.T (univ : Set X)) := isOpen_Ioo.prod isOpen_univ
  have hx : (t,x) ∈ box Z.c.T univ := ⟨Strip.time_flow Z ht,trivial⟩
  have hs : DifferentiableAt ℝ (Strip.spatial O α i) (t,x) :=
    ((Z.D.Ymap_smooth O.W.Q α (Strip.key Z i)).contDiffAt (ho.mem_nhds hx)).differentiableAt
      (by simp)
  have he := spacetime.hasFDerivAt.comp (t,x) (hasFDerivAt_fst.prodMk hs.hasFDerivAt)
  exact DFunLike.congr_fun he.fderiv v

private theorem point_bound (s : ℝ) (x : X) : ‖point s x‖ ≤ ‖s‖ + ‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  have he : ‖point s x‖^2 = ‖s‖^2 + ‖x‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ]
    simp
  rw [he]
  nlinarith [mul_nonneg (norm_nonneg s) (norm_nonneg x)]

theorem path_bound (ht : t ∈ Strip.times Z) (x : X) :
    ‖fderiv ℝ (Strip.path O α i) (t,x)‖ ≤ 1 + Z.c.C := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith [Z.c.C_ge]) fun v => ?_
  rw [path_derivative O α i ht,add_mul,one_mul]
  exact (point_bound _ _).trans (add_le_add (norm_fst_le v)
    ((fderiv ℝ (Strip.spatial O α i) (t,x)).le_of_opNorm_le
      (O.bounds α (Strip.key Z i) (Strip.time_extended Z ht) x).2.2.1 v))

theorem path_inverse_bound (ht : t ∈ Strip.times Z) (hx : x ∈ Labels.extended Z.selection i) :
    ‖(fderiv ℝ (Strip.path O α i) (t,x)).inverse‖ ≤ Z.c.C := by
  let f := Strip.spatial O α i
  let r := Strip.reverse O α i
  let F : Param → Param := fun z => (z.1,f z)
  have ho : IsOpen (box Z.c.T (univ : Set X)) := isOpen_Ioo.prod isOpen_univ
  have hf : DifferentiableAt ℝ f (t,x) :=
    ((Z.D.Ymap_smooth O.W.Q α (Strip.key Z i)).contDiffAt
      (ho.mem_nhds ⟨Strip.time_flow Z ht,trivial⟩)).differentiableAt (by simp)
  have hr : DifferentiableAt ℝ r (F (t,x)) :=
    ((Z.D.Xmap_smooth O.W.Q α (Strip.key Z i)).contDiffAt
      (ho.mem_nhds ⟨Strip.time_flow Z ht,trivial⟩)).differentiableAt (by simp)
  have he : r ∘ F =ᶠ[𝓝 (t,x)] Prod.snd := by
    filter_upwards [ho.mem_nhds (show (t,x) ∈ box Z.c.T univ from
      ⟨Strip.time_flow Z ht,trivial⟩)] with y hy
    exact Z.D.inverse_forward O.W.Q α (Strip.key Z i) hy.1 y.2
  have hd := (hr.hasFDerivAt.comp (t,x) (hasFDerivAt_fst.prodMk hf.hasFDerivAt)).fderiv
  have hd' : fderiv ℝ (r ∘ F) (t,x) = _ := hd
  rw [he.fderiv_eq,hasFDerivAt_snd.fderiv] at hd'
  have hi := (pullback O α i).invertible (mem_domain i ht hx)
  have hb : ‖fderiv ℝ r (F (t,x))‖ ≤ Z.c.C :=
    (O.bounds α (Strip.key Z i) (Strip.time_extended Z ht) _).2.2.2
  refine ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans Z.c.C_ge) fun w => ?_
  obtain ⟨v,rfl⟩ := hi.surjective w
  rw [hi.inverse_apply_self,path_derivative O α i ht,Prod.norm_def]
  apply max_le
  · have hh := PiLp.norm_apply_le (point v.1 (fderiv ℝ f (t,x) v)) 0
    exact hh.trans (le_mul_of_one_le_left (norm_nonneg _) Z.c.C_ge)
  have hv : fderiv ℝ r (F (t,x)) (v.1,fderiv ℝ f (t,x) v) = v.2 :=
    DFunLike.congr_fun hd'.symm v
  have h₁ := (fderiv ℝ r (F (t,x))).le_of_opNorm_le hb (v.1,fderiv ℝ f (t,x) v)
  rw [hv] at h₁
  apply h₁.trans
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans Z.c.C_ge)
  rw [Prod.norm_def]
  refine max_le (PiLp.norm_apply_le (point v.1 (fderiv ℝ f (t,x) v)) 0) ?_
  simpa only [Einstein.spacePart_point] using
    Einstein.NormalFlow.spacePart_le (point v.1 (fderiv ℝ f (t,x) v))

end Curvature.Graph.FirstJets
