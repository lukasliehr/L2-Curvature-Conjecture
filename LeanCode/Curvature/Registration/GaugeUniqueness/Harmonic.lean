import Curvature.Registration.GaugeUniqueness.Data
import Curvature.Registration.Gauge.Buffer.Domain

/-!
# A harmonic coordinate system about the original cap

Only the time input of the linear existence result is translated. If the
clock is harmonic, replace the time output by the exact translated clock
before choosing an inverse neighbourhood.

See `st:registration:gauge-uniqueness`.
-/

open Filter Module Set Metric
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Registration.Gauge

open Einstein
open Sobolev (axis Domain)


variable {O U : Set X} {b r : ℝ} {g : Field} {A : Prop} {Z : X → X}

theorem project_deriv {x : X} (hd : DifferentiableAt ℝ Z x) (v : X) (i : Fin 4) :
    fderiv ℝ (fun y => Z y i) x v = (fderiv ℝ Z x v) i := by
  let L : X →L[ℝ] ℝ := EuclideanSpace.proj i
  change fderiv ℝ (L ∘ Z) x v = _
  rw [(L.hasFDerivAt.comp x hd.hasFDerivAt).fderiv]
  rfl

private theorem shifted_clock (b : ℝ) (g : Field) (x : X) :
    scalarWave g (fun y => y 0 - b) x = scalarWave g (coordinate 0) x := by
  change scalarWave g (fun y => coordinate 0 y - b) x = _
  simp only [scalarWave,fderiv_sub_const]

private theorem raw_coordinates (h : Datum O b r g) (hr : 0 < r) :
    ∃ U Z, Coordinates O b r g False U Z := by
  obtain ⟨V,K,ho,hv,hO,hg⟩ := h.region hr
  obtain ⟨T,R,hT,hR,ht⟩ := cylinder_buffer hr ho hv
  obtain ⟨s,hs,hs'⟩ := exists_between hR
  let W := shift b ⁻¹' V
  have hw : IsOpen W := ho.preimage (smooth_shift b).continuous
  have hb : spacetime '' (Icc (-T) T ×ˢ closedBall 0 R) ⊆ W := by
    rintro _ ⟨⟨t,y⟩,⟨ht',hy⟩,rfl⟩
    change shift b (point t y) ∈ V
    rw [shift_point]
    exact ht _ (by constructor <;> linarith [ht'.1,ht'.2]) y hy
  obtain ⟨Y,hy,he,hi⟩ := LocalWave.harmonic_functions (hr.trans hs) hs' hT hw hb
    ((h.smooth.mono hO).comp (smooth_shift b).contDiffOn (mapsTo_preimage _ _))
    (hg.comp (mapsTo_preimage _ _))
  let D := shift (-b) ⁻¹' LocalWave.domain T s
  have hD : D ⊆ O := by
    intro x hx
    have hu : shift (-b) x ∈ W := hb ((image_mono (Set.prod_mono Ioo_subset_Icc_self
      ((ball_subset_ball hs'.le).trans ball_subset_closedBall))) hx)
    change shift b (shift (-b) x) ∈ V at hu
    exact hO ((shift_neg b x) ▸ hu)
  have hc : cap b r ⊆ D := by
    rw [cap_image]
    rintro _ ⟨y,hy,rfl⟩
    change shift (-b) (point b y) ∈ LocalWave.domain T s
    rw [shift_point,add_neg_cancel]
    exact LocalWave.mem_domain ⟨neg_neg_of_pos hT,hT⟩ (closedBall_subset_ball hs hy)
  refine ⟨D,Y ∘ shift (-b), (LocalWave.domain_open _ _).preimage (smooth_shift _).continuous,
    hc,hD,hy.comp (smooth_shift _).contDiffOn (mapsTo_preimage _ _),?_,?_,False.elim⟩
  · intro x hx μ
    exact (wave_translate g (fun y => Y y μ) b x).symm.trans (he _ hx μ)
  · intro y hy'
    change shift (-b) (point b y) ∈ LocalWave.domain T s at hy'
    rw [shift_point,add_neg_cancel] at hy'
    have hcy : y ∈ ball 0 s := by
      obtain ⟨⟨t,z⟩,⟨_,hz⟩,he⟩ := hy'
      have hi' : (t,z) = ((0:ℝ),y) := spacetime.injective he
      exact (show z = y from congrArg Prod.snd hi') ▸ hz
    obtain ⟨h₁,h₂⟩ := hi y hcy
    have hb' : shift (-b) (point b y) = point 0 y := by rw [shift_point,add_neg_cancel]
    refine ⟨(congrArg Y hb').trans h₁,?_⟩
    change fderiv ℝ (fun x => Y (x + -b • axis 0)) (point b y) (axis 0) = _
    rw [fderiv_comp_add_right]
    change fderiv ℝ Y (shift (-b) (point b y)) _ = _
    rwa [hb']

theorem Datum.coordinates (h : Datum O b r g) (hr : 0 < r) (ha : A → Clock O g) :
    ∃ U Z, Coordinates O b r g A U Z := by
  obtain ⟨U,Z,hz⟩ := raw_coordinates h hr
  by_cases hp : A
  · let Y (x : X) : X := WithLp.toLp 2 fun i => if i = 0 then x 0 - b else Z x i
    have hy : ContDiffOn ℝ ∞ Y U := by
      have hh : ContDiffOn ℝ ∞ (fun x : X => fun i : Fin 4 =>
          if i = 0 then x 0 - b else Z x i) U := by
        apply contDiffOn_pi.mpr
        intro i
        by_cases hi : i = 0
        · simp only [if_pos hi]
          exact ((EuclideanSpace.proj 0 : X →L[ℝ] ℝ).contDiff.contDiffOn).sub contDiffOn_const
        · simp only [if_neg hi]
          exact (EuclideanSpace.proj i : X →L[ℝ] ℝ).contDiff.comp_contDiffOn hz.smooth
      exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp_contDiffOn hh
    refine ⟨U,Y,hz.openSet,hz.contains,hz.subset,hy,?_,?_,fun _ x _ => by simp [Y]⟩
    · intro x hx i
      by_cases hi : i = 0
      · simp only [Y,if_pos hi]
        exact (shifted_clock b g x).trans (ha hp x (hz.subset hx))
      · simp only [Y,if_neg hi]
        exact hz.waves x hx i
    · intro y hy'
      obtain ⟨h₁,h₂⟩ := hz.initial y hy'
      have hn := hz.openSet.mem_nhds hy'
      constructor
      · ext i
        by_cases hi : i = 0 <;> simp [Y,hi,h₁]
      · ext i
        rw [← project_deriv ((hy.contDiffAt hn).differentiableAt (by simp))]
        by_cases hi : i = 0
        · subst i
          have hEq : (fun x => Y x 0) = fun x => coordinate 0 x - b := by
            funext x
            simp [Y,coordinate]
          rw [hEq,fderiv_sub_const,coordinate_derivative]
          simp [axis]
        · simp only [Y,if_neg hi]
          rw [project_deriv ((hz.smooth.contDiffAt hn).differentiableAt (by simp)),h₂]
  · exact ⟨U,Z,hz.openSet,hz.contains,hz.subset,hz.smooth,hz.waves,hz.initial,
      fun h₁ => (hp h₁).elim⟩

end Curvature.Registration.Gauge
