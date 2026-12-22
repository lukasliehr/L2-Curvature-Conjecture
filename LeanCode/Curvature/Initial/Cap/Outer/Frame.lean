import Curvature.Initial.Cap.Outer.Round

/-!
# Frame independence of the shell test

Lemma `st:fd096-3:outer-integrals`. The round square sum in each
Cartesian multi-index can be tested using a single orthonormal
basis at each direction. Commutation moves the spatial word to
the inside before changing the angular basis.
-/

open Filter MeasureTheory Set Manifold
open scoped Matrix.Norms.Frobenius ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.Cap.Outer
open Sobolev (directional classicalGradient axis)
open Angular (Sphere)
open CapArea (Frame)
open Inversion (Seed)
open Coercivity (radial)
open Extension.Classical (classicalPartial)
open Weighted (Index degree)

local notation "A" => ModelWithCorners.prod 𝓘(ℝ,X) (𝓡 2)

variable {u : Seed} {w : Sphere}

theorem mixed_entry (hu : ContMDiff A 𝓘(ℝ,ℝ) ∞ u) (b : Frame w)
    (a : Index) (t : List J) (x : X) :
    classicalPartial a (angular b u t) x =
      directional (t.map (angleSlot b))
        (fun v => directional ((Mixed.word a).map horizontal) (lift u) (x,v)) w.val := by
  let s := Mixed.word a
  have hf := smooth_lift hu
  have he := test_perm hf b (List.perm_append_comm (l₁ := spaceList s) (l₂ := angleList t)) x
  rw [spatial_test hf] at he
  have h₁ : (fun y => test b (angleList t) (lift u) (y,w.val)) = angular b u t :=
    funext (angle_test hf b t)
  rw [h₁] at he
  rw [classicalPartial,← Mixed.derivs_axis]
  refine he.trans ?_
  rw [test,List.map_append,append,spaceList,List.map_map]
  exact angle_test (smooth hf (s.map horizontal)) b t x

theorem angularSize_eq (hu : ContMDiff A 𝓘(ℝ,ℝ) ∞ u) (b c : Frame w)
    (a : Index) (j : ℕ) (x : X) :
    angularSize b u a j x = angularSize c u a j x := by
  let f := fun v => directional ((Mixed.word a).map horizontal) (lift u) (x,v)
  have hc : ContDiffOn ℝ ∞ f {0}ᶜ :=
    (smooth (smooth_lift hu) _).comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hz => hz)
  let T := iteratedFDeriv ℝ j f w.val
  have he (d : Frame w) : angularSize d u a j x = Real.sqrt (Coercivity.square d T) := by
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun k _ => congrArg (· ^ 2) ?_)
    rw [mixed_entry hu,List.map_ofFn]
    exact Sobolev.directional_eq_iteratedFDeriv isClosed_singleton.isOpen_compl
      (hc.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)) le_rfl _
      (show w.val ∈ ({0} : Set X)ᶜ from ne_zero_of_mem_unit_sphere w)
  rw [he,he,Coercivity.square_invariant b c]

theorem Phase.of_frame {D η : ℝ} (hu : ContMDiff A 𝓘(ℝ,ℝ) ∞ u)
    (hf : ∀ x : X, 3/2 ≤ ‖x‖ → ∀ w : Sphere, u (x,w) = ⟪x,w.val⟫)
    (hc : ∀ x : X, ∀ w : Sphere, ‖classicalGradient (fun y => u (y,w)) x - w.val‖ ≤ 1/4)
    (b : ∀ w, Frame w)
    (hs : ∀ x ∈ band, ∀ w : Sphere, ∀ a : Index, degree a ∈ Icc 1 4 → ∀ j ≤ 2,
      angularSize (b w) (Bounds.deviation u) a j x ≤ D*η) :
    Phase D η u := by
  refine ⟨hu,hf,hc,?_⟩
  intro x hx w e a ha j hj
  rw [angularSize_eq (u := Bounds.deviation u) (hu.sub Inversion.flat_smooth_phase) e (b w)]
  exact hs x hx w a ha j hj

end Curvature.Initial.Cap.Outer
