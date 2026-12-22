import Curvature.Initial.Cap.Outer.Slices
import Curvature.Initial.Inversion.Integrals.Phase
import Curvature.Initial.Bounds.Geometry

/-!
# Phase hypotheses on the cap shell

Lemma `st:fd096-3:outer-integrals`. The hypotheses use ordinary
Cartesian multi-indices and square sums over the round slots.
The estimate below permits any ordering of the derivative slots.
Outside the closed shell the phase error vanishes on a neighbourhood.
-/

open Filter Set Manifold
open scoped ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.Cap.Outer
open Sobolev (directional classicalGradient axis)
open Angular (Sphere)
open CapArea (Frame)
open Inversion (Seed)
open Coercivity (radial radial_unit)
open Extension.Classical (classicalPartial)
open Weighted (Index degree)

def r₀ : ℝ := 11/16
def r₁ : ℝ := 23/32
def region := {x : X | r₀ ≤ ‖x‖}
def band := {x : X | r₀ ≤ ‖x‖ ∧ ‖x‖ ≤ 3/2}

def angular {w : Sphere} (b : Frame w) (u : Seed) (k : List J) (x : X) :=
  directional (k.map (angleSlot b)) (fun v => u (x,radial v)) w.val

theorem angular_zero {w : Sphere} (b : Frame w) (u : Seed) (x : X) :
    angular b u [] x = u (x,w) := by simp [angular,directional]

theorem angular_one {w : Sphere} (b : Frame w) (u : Seed) (i : J) (x : X) :
    angular b u [i] x = AngularChain.d (fun z => u (x,z)) w (b i) := rfl

local notation "A" => ModelWithCorners.prod 𝓘(ℝ,X) (𝓡 2)

theorem angular_pair {w : Sphere} (b : Frame w) {u : Seed}
    (hu : ContMDiff A 𝓘(ℝ,ℝ) ∞ u) (i j : J) (x : X) :
    angular b u [i,j] x = AngularChain.H (fun z => u (x,z)) w (b i) (b j) := by
  have hc : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ (fun z => u (x,z)) :=
    hu.comp (contMDiff_const.prodMk contMDiff_id)
  exact angular_two (AngularChain.extension (hc w)) _ _

def angularSize {w : Sphere} (b : Frame w) (u : Seed) (a : Index) (j : ℕ) (x : X) :=
  Real.sqrt (∑ k : Fin j → J, (classicalPartial a (angular b u (List.ofFn k)) x)^2)

structure Phase (D η : ℝ) (u : Seed) : Prop where
  smooth : ContMDiff A 𝓘(ℝ,ℝ) ∞ u
  flat : ∀ x : X, 3/2 ≤ ‖x‖ → ∀ w : Sphere, u (x,w) = ⟪x,w.val⟫
  close : ∀ x : X, ∀ w : Sphere, ‖classicalGradient (fun y => u (y,w)) x - w.val‖ ≤ 1/4
  shell : ∀ x ∈ band, ∀ {w : Sphere} (b : Frame w) (a : Index),
    degree a ∈ Icc 1 4 → ∀ j ≤ 2, angularSize b (Bounds.deviation u) a j x ≤ D*η

def error (u : Seed) := lift (Bounds.deviation u)

namespace Phase
variable {D η : ℝ} {u : Seed} (h : Phase D η u) {x : X} {w : Sphere}
include h

theorem smooth_error : ContDiffOn ℝ ∞ (error u) Ω :=
  smooth_lift (h.smooth.sub Inversion.flat_smooth_phase)

theorem angular_smooth (b : Frame w) (k : List J) :
    ContDiff ℝ ∞ (angular b (Bounds.deviation u) k) := by
  have he : angular b (Bounds.deviation u) k =
      fun y => test b (angleList k) (error u) (y,w.val) :=
    funext fun y => (angle_test h.smooth_error b k y).symm
  rw [he]
  exact smooth_slice (Outer.smooth h.smooth_error _) _

theorem ordered (hx : x ∈ band) (b : Frame w) (s : List I) (t : List J)
    (hs : s.length ∈ Icc 1 4) (ht : t.length ≤ 2) :
    |test b (spaceList s ++ angleList t) (error u) (x,w.val)| ≤ D*η := by
  have he : degree (Sobolev.multiplicity s) = s.length := by
    have hu := (Sobolev.coordinateDirections_perm s).length_eq
    rw [List.length_map,Sobolev.coordinateDirections_length] at hu
    exact hu.symm
  have hd := h.shell x hx b (Sobolev.multiplicity s) (he.symm ▸ hs) t.length ht
  rw [spatial_test h.smooth_error]
  have ha : (fun y => test b (angleList t) (error u) (y,w.val)) =
      angular b (Bounds.deviation u) t := funext (angle_test h.smooth_error b t)
  rw [ha,Annulus.Auxiliary.word_eq (h.angular_smooth b t)]
  refine le_trans (Real.le_sqrt_of_sq_le ?_) hd
  rw [sq_abs]
  simpa only [List.ofFn_get] using Finset.single_le_sum (s := Finset.univ)
    (f := fun k : Fin t.length → J =>
      (classicalPartial (Sobolev.multiplicity s) (angular b (Bounds.deviation u) (List.ofFn k)) x)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ t.get)

theorem mixed (hx : x ∈ band) (b : Frame w) (l : List Dir) (hl : l.length ≤ 2)
    (s : List I) (hs : s.length ∈ Icc 1 2) :
    |test b l (directional (s.map horizontal) (error u)) (x,w.val)| ≤ D*η := by
  obtain ⟨q,t,hq,ht⟩ := separate l
  have hp : (l ++ spaceList s).Perm (spaceList (s++q) ++ angleList t) := by
    unfold spaceList
    rw [List.map_append,List.append_assoc]
    exact List.perm_append_comm.trans (hq.append_left _)
  have he := test_perm h.smooth_error b hp x
  rw [test,List.map_append,append,spaceList,List.map_map] at he
  exact (congrArg abs he).trans_le (h.ordered hx b _ _ (by
    obtain ⟨h₁,h₂⟩ := hs
    rw [List.length_append,mem_Icc]; omega) (by omega))

theorem outside (hx : 3/2 < ‖x‖) (w : Sphere) (l : List Pair) :
    directional l (error u) (x,w.val) = 0 := by
  have he : error u =ᶠ[𝓝 (x,w.val)] fun _ => 0 := by
    filter_upwards [((continuous_fst (Y := X)).norm.continuousAt.eventually (lt_mem_nhds hx))]
      with y hy
    exact sub_eq_zero.mpr (h.flat y.1 (le_of_lt hy) _)
  rw [(Sobolev.directional_congr he _).eq_of_nhds]
  have h₀ (k : List Pair) : directional k (fun _ => (0:ℝ)) = 0 := by
    induction k with
    | nil => rfl
    | cons i k ih => funext z; rw [directional,ih]; simp
  rw [h₀]; rfl

end Phase
end Curvature.Initial.Cap.Outer
