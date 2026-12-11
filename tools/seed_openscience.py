#!/usr/bin/env python3
"""Build the seed OpenScience_WM multi-discipline world model (Math, Physics, CS, Neuroscience).

Every formal definition, theorem, derivation, observation, and computed evidence link is appended
through Gate and mechanically verified by wmfs.py + fel.py.
"""
import json
import shutil
import sys
from pathlib import Path

from gate import Gate
from wmfs import Checker
from wmfs_desk import build_desk, compute_metrics, render_html

ROOT = Path(__file__).resolve().parent.parent
WM = ROOT / "OpenScience_WM"
OWNER = "openscience-gate"


def init_folder():
    if WM.exists():
        shutil.rmtree(WM)
    (WM / "definitions").mkdir(parents=True)
    (WM / "wmfs.json").write_text(
        json.dumps({"format": "0.2", "name": "OpenScience World Model", "owner": OWNER}, indent=2) + "\n",
        encoding="utf-8",
    )
    (WM / "hypotheses.jsonl").write_text("", encoding="utf-8")
    (WM / "observations.jsonl").write_text("", encoding="utf-8")
    (WM / "archived-ids.txt").write_text("", encoding="utf-8")


def add_batch(proposals, author="seed-builder", definitions_file="definitions/core.jsonl"):
    gate = Gate(WM, author=author, adopt=True, definitions_file=definitions_file)
    records, problems = gate.add(proposals)
    if problems:
        raise RuntimeError(f"Batch failed ({definitions_file}):\n" + "\n".join(problems))
    return records


def build():
    init_folder()

    # 1. Core shared vocabulary & exact math links (no Lean needed; verified by felmath.py in ~1 ms)
    core_recs = add_batch([
        {"kind": "definition", "term": "scientific system", "text": "A scientific system is a kind of object."},
        {"kind": "definition", "term": "natural logarithm", "lean": "Real.log",
         "slots": [{"name": "X", "type": "ratio"}],
         "text": "The natural_log of a ratio X is a ratio."},
        {"kind": "definition", "term": "square root", "lean": "Real.sqrt",
         "slots": [{"name": "X", "type": "ratio"}],
         "text": "The sqrt of a ratio X is a ratio."},
        {"kind": "definition", "term": "exponential", "lean": "Real.exp",
         "slots": [{"name": "X", "type": "ratio"}],
         "text": "The exp of a ratio X is a ratio."},
        {"kind": "definition", "term": "pi", "lean": "Real.pi",
         "slots": [],
         "text": "The constant_pi is a ratio."},
        {"kind": "definition", "term": "absolute value", "lean": "abs",
         "slots": [{"name": "X", "type": "ratio"}],
         "text": "The abs_val of a ratio X is a ratio."},
    ], author="seed-core", definitions_file="definitions/core.jsonl")

    # 2. Mathematics: checked theorems + open derivations & informal frontier claims
    math_recs = add_batch([
        {"kind": "definition", "term": "probability model", "text": "A probability model is a kind of scientific system."},
        {"kind": "definition", "term": "fair_coin", "text": "A probability model named fair_coin."},
        {"kind": "definition", "term": "surprisal_nats",
         "slots": [{"name": "M", "type": "probability model"}],
         "text": "The surprisal_nats of a probability model M is a ratio."},
        # Pure checked FEL theorems (0 observations behind them)
        {
            "kind": "hypothesis", "form": "fel",
            "text": "The constant_pi is between 3.14159265 and 3.14159266.",
            "from": [],
            "proof": {"steps": [
                {"rule": "compute", "from": [], "statement": "The constant_pi is between 3.14159265 and 3.14159266."},
            ]},
        },
        {
            "kind": "hypothesis", "form": "fel",
            "text": "The natural_log of 2 is between 0.69314718 and 0.69314719.",
            "from": [],
            "proof": {"steps": [
                {"rule": "compute", "from": [], "statement": "The natural_log of 2 is between 0.69314718 and 0.69314719."},
            ]},
        },
        {
            "kind": "hypothesis", "form": "fel",
            "text": "The sqrt of 2 is between 1.41421356 and 1.41421357.",
            "from": [],
            "proof": {"steps": [
                {"rule": "compute", "from": [], "statement": "The sqrt of 2 is between 1.41421356 and 1.41421357."},
            ]},
        },
        {
            "kind": "hypothesis", "form": "fel",
            "text": "The exp of 1 is between 2.71828182 and 2.71828183.",
            "from": [],
            "proof": {"steps": [
                {"rule": "compute", "from": [], "statement": "The exp of 1 is between 2.71828182 and 2.71828183."},
            ]},
        },
        {
            "kind": "definition", "term": "fair_coin_surprisal_def", "subkind": "assumption",
            "text": "The surprisal_nats of fair_coin is the natural_log of 2.",
        },
        {
            "kind": "hypothesis", "form": "fel",
            "text": "The surprisal_nats of fair_coin is greater than 0.693.",
            "from": ["#7"],
            "proof": {"steps": [
                {"rule": "premise", "record": "#7", "statement": "The surprisal_nats of fair_coin is the natural_log of 2."},
                {"rule": "compute", "from": [1], "statement": "The surprisal_nats of fair_coin is greater than 0.693."},
            ]},
        },
        # Unverified FEL derivation left intentionally open on the Desk for contributors to prove!
        {
            "kind": "hypothesis", "form": "fel",
            "text": "The product of the constant_pi and the sqrt of 2 is between 4.44288 and 4.44289.",
            "from": ["#3", "#5"],
        },
        # Frontier informal math claims for formalization / Lean bridges
        {
            "kind": "hypothesis", "form": "informal", "from": [core_recs[0]["id"]],
            "text": "Shannon source coding theorem: the expected code length per symbol of any uniquely decodable binary code for a discrete source is at least the Shannon entropy H(X) in bits.",
        },
        {
            "kind": "hypothesis", "form": "informal", "from": [core_recs[0]["id"]],
            "text": "Noether's first theorem: every differentiable continuous symmetry of the action of a physical system corresponds to a conserved current and conservation law.",
        },
        {
            "kind": "hypothesis", "form": "informal", "from": [core_recs[0]["id"]],
            "text": "Definition compression hub hypothesis (Grothendieck / MDL): in a formal mathematical library such as Mathlib, definitions with the highest downstream reuse and proof-length reduction predict future theorem centrality better than local citation count.",
        },
        {
            "kind": "hypothesis", "form": "informal", "from": [core_recs[0]["id"]],
            "text": "Kolmogorov complexity K(x) is uncomputable for general strings x, yet bounded-time description length provides a computable upper bound for inductive model selection.",
        },
    ], author="seed-math", definitions_file="definitions/math.jsonl")

    # 3. Physics: Landauer erasure (proved + supported), Photon E=hf (proved + supported),
    #    Non-relativistic regime violation (intentional desk conflict!), cryogenic open prediction!
    phys_recs = add_batch([
        {"kind": "definition", "term": "physical system", "text": "A physical system is a kind of scientific system."},
        {"kind": "definition", "term": "erasure device", "text": "An erasure device is a kind of physical system."},
        {"kind": "definition", "term": "colloid_bit_300k", "text": "An erasure device named colloid_bit_300k."},
        {"kind": "definition", "term": "cryo_bit_4k", "text": "An erasure device named cryo_bit_4k."},
        {"kind": "definition", "term": "bath_temperature",
         "slots": [{"name": "D", "type": "erasure device"}],
         "text": "The bath_temperature of an erasure device D is a temperature."},
        {"kind": "definition", "term": "boltzmann_k",
         "slots": [{"name": "D", "type": "erasure device"}],
         "text": "The boltzmann_k of an erasure device D is an entropy."},
        {"kind": "definition", "term": "landauer_min_energy",
         "slots": [{"name": "D", "type": "erasure device"}],
         "text": "The landauer_min_energy of an erasure device D is an energy."},
        {
            "kind": "definition", "term": "room_temp_landauer_frame", "subkind": "assumption",
            "text": "The bath_temperature of colloid_bit_300k is 300 K and the boltzmann_k of colloid_bit_300k is 1.380649e-23 J_per_K and the landauer_min_energy of colloid_bit_300k is the product of the product of the boltzmann_k of colloid_bit_300k and the bath_temperature of colloid_bit_300k and the natural_log of 2.",
            "regime": [{"quantity": "bath_temperature", "min": "290", "max": "310", "unit": "K"}],
        },
        {
            "kind": "hypothesis", "form": "fel",
            "text": "The landauer_min_energy of colloid_bit_300k is between 2.870e-21 J and 2.872e-21 J.",
            "from": ["#7"],
            "prediction": {"quantity": "erasure_energy", "min": "2.870e-21", "max": None, "unit": "J"},
            "proof": {"steps": [
                {"rule": "premise", "record": "#7", "statement": "The bath_temperature of colloid_bit_300k is 300 K and the boltzmann_k of colloid_bit_300k is 1.380649e-23 J_per_K and the landauer_min_energy of colloid_bit_300k is the product of the product of the boltzmann_k of colloid_bit_300k and the bath_temperature of colloid_bit_300k and the natural_log of 2."},
                {"rule": "and_elim", "from": [1], "statement": "The bath_temperature of colloid_bit_300k is 300 K."},
                {"rule": "and_elim", "from": [1], "statement": "The boltzmann_k of colloid_bit_300k is 1.380649e-23 J_per_K."},
                {"rule": "and_elim", "from": [1], "statement": "The landauer_min_energy of colloid_bit_300k is the product of the product of the boltzmann_k of colloid_bit_300k and the bath_temperature of colloid_bit_300k and the natural_log of 2."},
                {"rule": "compute", "from": [2, 3, 4], "statement": "The landauer_min_energy of colloid_bit_300k is between 2.870e-21 J and 2.872e-21 J."},
            ]},
        },
        {
            "kind": "observation", "form": "informal",
            "text": "Colloidal optical-tweezer 1-bit erasure at 300 K (Berut et al. style slow-cycle measurement): dissipated heat 3.10 +/- 0.15 zJ.",
            "measured": {"quantity": "erasure_energy", "value": "3.10", "unit": "zJ", "uncertainty": "0.15"},
            "conditions": "silica bead in double-well optical trap, bath T = 300 K, slow quasi-static cycle",
            "intervention": "tilted double-well optical potential to reset 1 bit to state 0",
        },
        {
            "kind": "hypothesis", "form": "informal",
            "text": "Measured 300 K bit erasure heat (3.10 +/- 0.15 zJ) lies strictly above Landauer lower bound 2.870e-21 J.",
            "from": ["#9"],
            "evidence": {"observation": "#9", "hypothesis": "#8", "relation": "supports", "method": "computed"},
        },
        # Open testable prediction at cryogenic 4.2 K (no observation yet -> appears on Problem Desk!)
        {
            "kind": "definition", "term": "cryo_landauer_frame", "subkind": "assumption",
            "text": "The bath_temperature of cryo_bit_4k is 4.2 K and the boltzmann_k of cryo_bit_4k is 1.380649e-23 J_per_K and the landauer_min_energy of cryo_bit_4k is the product of the product of the boltzmann_k of cryo_bit_4k and the bath_temperature of cryo_bit_4k and the natural_log of 2.",
            "regime": [{"quantity": "bath_temperature", "min": "4.0", "max": "4.4", "unit": "K"}],
        },
        {
            "kind": "hypothesis", "form": "fel",
            "text": "The landauer_min_energy of cryo_bit_4k is between 4.01e-23 J and 4.03e-23 J.",
            "from": ["#11"],
            "prediction": {"quantity": "erasure_energy", "min": "4.01e-23", "max": None, "unit": "J"},
            "proof": {"steps": [
                {"rule": "premise", "record": "#11", "statement": "The bath_temperature of cryo_bit_4k is 4.2 K and the boltzmann_k of cryo_bit_4k is 1.380649e-23 J_per_K and the landauer_min_energy of cryo_bit_4k is the product of the product of the boltzmann_k of cryo_bit_4k and the bath_temperature of cryo_bit_4k and the natural_log of 2."},
                {"rule": "and_elim", "from": [1], "statement": "The bath_temperature of cryo_bit_4k is 4.2 K."},
                {"rule": "and_elim", "from": [1], "statement": "The boltzmann_k of cryo_bit_4k is 1.380649e-23 J_per_K."},
                {"rule": "and_elim", "from": [1], "statement": "The landauer_min_energy of cryo_bit_4k is the product of the product of the boltzmann_k of cryo_bit_4k and the bath_temperature of cryo_bit_4k and the natural_log of 2."},
                {"rule": "compute", "from": [2, 3, 4], "statement": "The landauer_min_energy of cryo_bit_4k is between 4.01e-23 J and 4.03e-23 J."},
            ]},
        },
        # Photon E = h * f (proved in eV!)
        {"kind": "definition", "term": "photon", "text": "A photon is a kind of physical system."},
        {"kind": "definition", "term": "green_laser_photon", "text": "A photon named green_laser_photon."},
        {"kind": "definition", "term": "optical_frequency",
         "slots": [{"name": "P", "type": "photon"}],
         "text": "The optical_frequency of a photon P is a frequency."},
        {"kind": "definition", "term": "planck_h",
         "slots": [{"name": "P", "type": "photon"}],
         "text": "The planck_h of a photon P is an action."},
        {"kind": "definition", "term": "photon_energy",
         "slots": [{"name": "P", "type": "photon"}],
         "text": "The photon_energy of a photon P is an energy."},
        {
            "kind": "definition", "term": "planck_einstein_frame", "subkind": "assumption",
            "text": "The planck_h of green_laser_photon is 6.62607015e-34 J_s and the optical_frequency of green_laser_photon is 5.635e14 Hz and the photon_energy of green_laser_photon is the product of the planck_h of green_laser_photon and the optical_frequency of green_laser_photon.",
        },
        {
            "kind": "hypothesis", "form": "fel",
            "text": "The photon_energy of green_laser_photon is between 2.32 eV and 2.34 eV.",
            "from": ["#18"],
            "prediction": {"quantity": "photon_energy", "min": "2.32", "max": "2.34", "unit": "eV"},
            "proof": {"steps": [
                {"rule": "premise", "record": "#18", "statement": "The planck_h of green_laser_photon is 6.62607015e-34 J_s and the optical_frequency of green_laser_photon is 5.635e14 Hz and the photon_energy of green_laser_photon is the product of the planck_h of green_laser_photon and the optical_frequency of green_laser_photon."},
                {"rule": "and_elim", "from": [1], "statement": "The planck_h of green_laser_photon is 6.62607015e-34 J_s."},
                {"rule": "and_elim", "from": [1], "statement": "The optical_frequency of green_laser_photon is 5.635e14 Hz."},
                {"rule": "and_elim", "from": [1], "statement": "The photon_energy of green_laser_photon is the product of the planck_h of green_laser_photon and the optical_frequency of green_laser_photon."},
                {"rule": "compute", "from": [2, 3, 4], "statement": "The photon_energy of green_laser_photon is between 2.32 eV and 2.34 eV."},
            ]},
        },
        {
            "kind": "observation", "form": "informal",
            "text": "Spectroscopic measurement of 532 nm Nd:YAG frequency-doubled green laser photon energy: 2.330 +/- 0.005 eV.",
            "measured": {"quantity": "photon_energy", "value": "2.330", "unit": "eV", "uncertainty": "0.005"},
            "conditions": "532 nm CW laser in air, grating spectrometer",
        },
        {
            "kind": "hypothesis", "form": "informal",
            "text": "Measured 532 nm photon energy (2.330 +/- 0.005 eV) supports the Planck-Einstein prediction [2.32, 2.34] eV.",
            "from": ["#20"],
            "evidence": {"observation": "#20", "hypothesis": "#19", "relation": "supports", "method": "computed"},
        },
        # Relativistic particle + intentional regime violation (shows WMFS catching out-of-regime usage!)
        {"kind": "definition", "term": "particle", "text": "A particle is a kind of physical system."},
        {"kind": "definition", "term": "beam_electron", "text": "A particle named beam_electron."},
        {"kind": "definition", "term": "particle_speed",
         "slots": [{"name": "P", "type": "particle"}],
         "text": "The particle_speed of a particle P is a velocity."},
        {"kind": "definition", "term": "rest_mass",
         "slots": [{"name": "P", "type": "particle"}],
         "text": "The rest_mass of a particle P is a mass."},
        {"kind": "definition", "term": "light_speed",
         "slots": [{"name": "P", "type": "particle"}],
         "text": "The light_speed of a particle P is a velocity."},
        {"kind": "definition", "term": "rest_energy",
         "slots": [{"name": "P", "type": "particle"}],
         "text": "The rest_energy of a particle P is an energy."},
        {
            "kind": "definition", "term": "non_relativistic_regime", "subkind": "assumption",
            "text": "The particle_speed of beam_electron is at most 3e7 m_per_s.",
            "regime": [{"quantity": "particle_speed", "min": "0", "max": "3e7", "unit": "m/s"}],
        },
        {
            "kind": "observation", "form": "fel",
            "text": "The particle_speed of beam_electron is 2.5e8 m_per_s.",
            "measured": {"quantity": "particle_speed", "value": "2.5e8", "unit": "m/s", "uncertainty": "1e6"},
            "conditions": "linear accelerator electron beam at 0.83 c",
        },
        {
            "kind": "hypothesis", "form": "informal",
            "text": "Newtonian kinetic energy estimate applied to beam_electron under the non_relativistic_regime assumption (deliberate out-of-regime case to replace with Lorentz gamma).",
            "from": ["#28", "#29"],
        },
        # Open unverified FEL derivation (electron rest energy E = m c^2 -> ~0.511 MeV)
        {
            "kind": "definition", "term": "electron_rest_mass_frame", "subkind": "assumption",
            "text": "The rest_mass of beam_electron is 9.1093837e-31 kg and the light_speed of beam_electron is 2.99792458e8 m_per_s and the rest_energy of beam_electron is the product of the rest_mass of beam_electron and the product of the light_speed of beam_electron and the light_speed of beam_electron.",
        },
        {
            "kind": "hypothesis", "form": "fel",
            "text": "The rest_energy of beam_electron is between 510 keV and 512 keV.",
            "from": ["#31"],
            "prediction": {"quantity": "electron_rest_energy", "min": "510", "max": "512", "unit": "keV"},
        },
        # Frontier informal physics claims ready for formalization
        {
            "kind": "hypothesis", "form": "informal", "from": ["#0"],
            "text": "Renormalization group universality: near a continuous phase transition, critical exponents depend only on spatial dimensionality and order-parameter symmetry, not on microscopic lattice details.",
        },
        {
            "kind": "hypothesis", "form": "informal", "from": ["#0"],
            "text": "Fluctuation-dissipation theorem: in linear response near thermal equilibrium, the dissipative response to an external perturbation is proportional to the equilibrium spontaneous fluctuation spectrum.",
        },
        {
            "kind": "hypothesis", "form": "informal", "from": ["#0"],
            "text": "Bekenstein bound: the maximum thermodynamic entropy S contained in a spherical region of radius R and total energy E is bounded above by (2 * pi * k_B * R * E) / (hbar * c).",
        },
    ], author="seed-physics", definitions_file="definitions/physics.jsonl")

    # 4. Computer Science: Memory transfer lower bound (proved + supported),
    #    Shannon-Hartley channel capacity (proved + supported), Amdahl open proof, informal CS principles!
    cs_recs = add_batch([
        {"kind": "definition", "term": "compute system", "text": "A compute system is a kind of scientific system."},
        {"kind": "definition", "term": "data_link_100g", "text": "A compute system named data_link_100g."},
        {"kind": "definition", "term": "payload_size",
         "slots": [{"name": "C", "type": "compute system"}],
         "text": "The payload_size of a compute system C is an information."},
        {"kind": "definition", "term": "link_rate",
         "slots": [{"name": "C", "type": "compute system"}],
         "text": "The link_rate of a compute system C is an information_rate."},
        {"kind": "definition", "term": "min_transfer_time",
         "slots": [{"name": "C", "type": "compute system"}],
         "text": "The min_transfer_time of a compute system C is a time."},
        {
            "kind": "definition", "term": "link_100g_spec", "subkind": "assumption",
            "text": "The payload_size of data_link_100g is 16 GiB and the link_rate of data_link_100g is 100 Gbps and the min_transfer_time of data_link_100g is the quotient of the payload_size of data_link_100g and the link_rate of data_link_100g.",
            "regime": [{"quantity": "link_rate", "min": "0", "max": "100", "unit": "Gbps"}],
        },
        {
            "kind": "hypothesis", "form": "fel",
            "text": "The min_transfer_time of data_link_100g is greater than 1.37 s.",
            "from": ["#5"],
            "prediction": {"quantity": "transfer_time", "min": "1.37", "max": None, "unit": "s"},
            "proof": {"steps": [
                {"rule": "premise", "record": "#5", "statement": "The payload_size of data_link_100g is 16 GiB and the link_rate of data_link_100g is 100 Gbps and the min_transfer_time of data_link_100g is the quotient of the payload_size of data_link_100g and the link_rate of data_link_100g."},
                {"rule": "and_elim", "from": [1], "statement": "The payload_size of data_link_100g is 16 GiB."},
                {"rule": "and_elim", "from": [1], "statement": "The link_rate of data_link_100g is 100 Gbps."},
                {"rule": "and_elim", "from": [1], "statement": "The min_transfer_time of data_link_100g is the quotient of the payload_size of data_link_100g and the link_rate of data_link_100g."},
                {"rule": "compute", "from": [2, 3, 4], "statement": "The min_transfer_time of data_link_100g is greater than 1.37 s."},
            ]},
        },
        {
            "kind": "observation", "form": "informal",
            "text": "RDMA 16 GiB tensor transfer over 100 Gbps Ethernet link: measured 1.48 +/- 0.04 s.",
            "measured": {"quantity": "transfer_time", "value": "1.48", "unit": "s", "uncertainty": "0.04"},
            "conditions": "RoCEv2 100 GbE point-to-point, MTU 9000, zero packet drops",
            "intervention": "transferred 16 GiB pinned host buffer across 100 GbE link",
        },
        {
            "kind": "hypothesis", "form": "informal",
            "text": "Measured 16 GiB transfer time (1.48 +/- 0.04 s) respects the 1.37 s wire-rate lower bound.",
            "from": ["#7"],
            "evidence": {"observation": "#7", "hypothesis": "#6", "relation": "supports", "method": "computed"},
        },
        # Shannon-Hartley AWGN Channel Capacity: B = 20 Msymbol/s (20 Mbps at 1 bit/sym), SNR+1 = 16 -> C = 80 Mbps
        {"kind": "definition", "term": "awgn_channel_20m", "text": "A compute system named awgn_channel_20m."},
        {"kind": "definition", "term": "base_symbol_rate",
         "slots": [{"name": "C", "type": "compute system"}],
         "text": "The base_symbol_rate of a compute system C is an information_rate."},
        {"kind": "definition", "term": "snr_plus_one",
         "slots": [{"name": "C", "type": "compute system"}],
         "text": "The snr_plus_one of a compute system C is a ratio."},
        {"kind": "definition", "term": "shannon_capacity",
         "slots": [{"name": "C", "type": "compute system"}],
         "text": "The shannon_capacity of a compute system C is an information_rate."},
        {
            "kind": "definition", "term": "awgn_shannon_frame", "subkind": "assumption",
            "text": "The base_symbol_rate of awgn_channel_20m is 20 Mbps and the snr_plus_one of awgn_channel_20m is 16 and the shannon_capacity of awgn_channel_20m is the product of the base_symbol_rate of awgn_channel_20m and the quotient of the natural_log of the snr_plus_one of awgn_channel_20m and the natural_log of 2.",
            "regime": [{"quantity": "snr_plus_one", "min": "1", "max": None, "unit": "ratio"}],
        },
        {
            "kind": "hypothesis", "form": "fel",
            "text": "The shannon_capacity of awgn_channel_20m is between 79.99 Mbps and 80.01 Mbps.",
            "from": ["#13"],
            "prediction": {"quantity": "achieved_throughput", "min": "0", "max": "80.01", "unit": "Mbps"},
            "proof": {"steps": [
                {"rule": "premise", "record": "#13", "statement": "The base_symbol_rate of awgn_channel_20m is 20 Mbps and the snr_plus_one of awgn_channel_20m is 16 and the shannon_capacity of awgn_channel_20m is the product of the base_symbol_rate of awgn_channel_20m and the quotient of the natural_log of the snr_plus_one of awgn_channel_20m and the natural_log of 2."},
                {"rule": "and_elim", "from": [1], "statement": "The base_symbol_rate of awgn_channel_20m is 20 Mbps."},
                {"rule": "and_elim", "from": [1], "statement": "The snr_plus_one of awgn_channel_20m is 16."},
                {"rule": "and_elim", "from": [1], "statement": "The shannon_capacity of awgn_channel_20m is the product of the base_symbol_rate of awgn_channel_20m and the quotient of the natural_log of the snr_plus_one of awgn_channel_20m and the natural_log of 2."},
                {"rule": "compute", "from": [2, 3, 4], "statement": "The shannon_capacity of awgn_channel_20m is between 79.99 Mbps and 80.01 Mbps."},
            ]},
        },
        {
            "kind": "observation", "form": "informal",
            "text": "LDPC-coded 20 MHz AWGN link at SNR = 15 (11.76 dB): measured error-free throughput 74.2 +/- 1.5 Mbps.",
            "measured": {"quantity": "achieved_throughput", "value": "74.2", "unit": "Mbps", "uncertainty": "1.5"},
            "conditions": "AWGN channel, 20 MHz bandwidth, SNR = 15, block length 64800",
        },
        {
            "kind": "hypothesis", "form": "informal",
            "text": "LDPC coded throughput (74.2 +/- 1.5 Mbps) stays within the Shannon-Hartley upper bound of 80.01 Mbps.",
            "from": ["#15"],
            "evidence": {"observation": "#15", "hypothesis": "#14", "relation": "supports", "method": "computed"},
        },
        # Open unverified FEL derivation: Amdahl's law speedup bound for 10% serial fraction
        {"kind": "definition", "term": "parallel_job", "text": "A compute system named parallel_job."},
        {"kind": "definition", "term": "serial_fraction",
         "slots": [{"name": "C", "type": "compute system"}],
         "text": "The serial_fraction of a compute system C is a ratio."},
        {"kind": "definition", "term": "max_speedup",
         "slots": [{"name": "C", "type": "compute system"}],
         "text": "The max_speedup of a compute system C is a ratio."},
        {
            "kind": "definition", "term": "amdahl_frame", "subkind": "assumption",
            "text": "The serial_fraction of parallel_job is 0.1 and the max_speedup of parallel_job is the quotient of 1 and the serial_fraction of parallel_job.",
        },
        {
            "kind": "hypothesis", "form": "fel",
            "text": "The max_speedup of parallel_job is at most 10.",
            "from": ["#20"],
        },
        # Frontier informal CS claims for formalization
        {
            "kind": "hypothesis", "form": "informal", "from": ["#0"],
            "text": "FLP impossibility theorem: in an asynchronous message-passing network, no deterministic consensus protocol can guarantee termination if even a single process may crash.",
        },
        {
            "kind": "hypothesis", "form": "informal", "from": ["#0"],
            "text": "CAP theorem: a distributed data store experiencing a network partition cannot simultaneously provide linearizable consistency and total availability.",
        },
        {
            "kind": "hypothesis", "form": "informal", "from": ["#0"],
            "text": "Chinchilla compute-optimal scaling hypothesis: for fixed training FLOPs C, cross-entropy loss of autoregressive language models is minimized when parameters N and training tokens D scale roughly linearly with sqrt(C).",
        },
        {
            "kind": "hypothesis", "form": "informal", "from": ["#0"],
            "text": "Curry-Howard correspondence: propositions correspond to types and formal proofs correspond to terminating programs inhabiting those types.",
        },
    ], author="seed-cs", definitions_file="definitions/computer_science.jsonl")

    # 5. Neuroscience: Membrane RC time constant (proved + supported with cross-unit Mohm*pF -> ms),
    #    PLUS public textbook myelinated vs unmyelinated axon conduction scaling (1 supported, 1 contradicted -> honest blame!)
    neuro_recs = add_batch([
        {"kind": "definition", "term": "neural system", "text": "A neural system is a kind of scientific system."},
        {"kind": "definition", "term": "cortical neuron", "text": "A cortical neuron is a kind of neural system."},
        {"kind": "definition", "term": "l5_pyramidal_cell", "text": "A cortical neuron named l5_pyramidal_cell."},
        {"kind": "definition", "term": "input_resistance",
         "slots": [{"name": "N", "type": "cortical neuron"}],
         "text": "The input_resistance of a cortical neuron N is a resistance."},
        {"kind": "definition", "term": "membrane_capacitance",
         "slots": [{"name": "N", "type": "cortical neuron"}],
         "text": "The membrane_capacitance of a cortical neuron N is a capacitance."},
        {"kind": "definition", "term": "membrane_tau",
         "slots": [{"name": "N", "type": "cortical neuron"}],
         "text": "The membrane_tau of a cortical neuron N is a time."},
        {
            "kind": "definition", "term": "passive_rc_membrane_frame", "subkind": "assumption",
            "text": "The input_resistance of l5_pyramidal_cell is 100 Mohm and the membrane_capacitance of l5_pyramidal_cell is 200 pF and the membrane_tau of l5_pyramidal_cell is the product of the input_resistance of l5_pyramidal_cell and the membrane_capacitance of l5_pyramidal_cell.",
            "regime": [{"quantity": "membrane_potential", "min": "-80", "max": "-55", "unit": "mV"}],
        },
        {
            "kind": "hypothesis", "form": "fel",
            "text": "The membrane_tau of l5_pyramidal_cell is 20 ms.",
            "from": ["#6"],
            "prediction": {"quantity": "membrane_tau", "min": "15", "max": "25", "unit": "ms"},
            "proof": {"steps": [
                {"rule": "premise", "record": "#6", "statement": "The input_resistance of l5_pyramidal_cell is 100 Mohm and the membrane_capacitance of l5_pyramidal_cell is 200 pF and the membrane_tau of l5_pyramidal_cell is the product of the input_resistance of l5_pyramidal_cell and the membrane_capacitance of l5_pyramidal_cell."},
                {"rule": "and_elim", "from": [1], "statement": "The input_resistance of l5_pyramidal_cell is 100 Mohm."},
                {"rule": "and_elim", "from": [1], "statement": "The membrane_capacitance of l5_pyramidal_cell is 200 pF."},
                {"rule": "and_elim", "from": [1], "statement": "The membrane_tau of l5_pyramidal_cell is the product of the input_resistance of l5_pyramidal_cell and the membrane_capacitance of l5_pyramidal_cell."},
                {"rule": "compute", "from": [2, 3, 4], "statement": "The membrane_tau of l5_pyramidal_cell is 20 ms."},
            ]},
        },
        {
            "kind": "observation", "form": "informal",
            "text": "Whole-cell patch-clamp current-step decay of L5 cortical pyramidal neuron: tau_m = 0.0194 +/- 0.0018 s (19.4 +/- 1.8 ms).",
            "measured": {"quantity": "membrane_tau", "value": "0.0194", "unit": "s", "uncertainty": "0.0018"},
            "conditions": "mouse cortical slice L5 pyramidal cell, V_rest = -68 mV, 34 C",
            "intervention": "injected -50 pA hyperpolarizing current step and fit single-exponential decay",
        },
        {
            "kind": "hypothesis", "form": "informal",
            "text": "Patch-clamp measurement (0.0194 +/- 0.0018 s) supports the RC membrane prediction [15, 25] ms.",
            "from": ["#8"],
            "evidence": {"observation": "#8", "hypothesis": "#7", "relation": "supports", "method": "computed"},
        },
        # Public textbook axon conduction scaling (Hursh 1939 / Erlanger-Gasser):
        # Applying linear myelinated scaling universally succeeds on myelinated A-alpha but fails on unmyelinated C-fibers -> honest regime blame!
        {"kind": "definition", "term": "axon", "text": "An axon is a kind of neural system."},
        {"kind": "definition", "term": "myelinated_a_alpha", "text": "An axon named myelinated_a_alpha."},
        {"kind": "definition", "term": "unmyelinated_c_fiber", "text": "An axon named unmyelinated_c_fiber."},
        {"kind": "definition", "term": "conduction_speed",
         "slots": [{"name": "A", "type": "axon"}],
         "text": "The conduction_speed of an axon A is a velocity."},
        {
            "kind": "definition", "term": "linear_hursh_conduction_frame", "subkind": "assumption",
            "text": "The conduction_speed of myelinated_a_alpha is greater than 50 m_per_s and the conduction_speed of unmyelinated_c_fiber is greater than 5 m_per_s.",
        },
        {
            "kind": "hypothesis", "form": "fel",
            "text": "The conduction_speed of myelinated_a_alpha is greater than 50 m_per_s.",
            "from": ["#14"],
            "prediction": {"quantity": "conduction_speed", "min": "50", "max": None, "unit": "m/s"},
            "proof": {"steps": [
                {"rule": "premise", "record": "#14", "statement": "The conduction_speed of myelinated_a_alpha is greater than 50 m_per_s and the conduction_speed of unmyelinated_c_fiber is greater than 5 m_per_s."},
                {"rule": "and_elim", "from": [1], "statement": "The conduction_speed of myelinated_a_alpha is greater than 50 m_per_s."},
            ]},
        },
        {
            "kind": "hypothesis", "form": "fel",
            "text": "The conduction_speed of unmyelinated_c_fiber is greater than 5 m_per_s.",
            "from": ["#14"],
            "prediction": {"quantity": "conduction_speed", "min": "5", "max": None, "unit": "m/s"},
            "proof": {"steps": [
                {"rule": "premise", "record": "#14", "statement": "The conduction_speed of myelinated_a_alpha is greater than 50 m_per_s and the conduction_speed of unmyelinated_c_fiber is greater than 5 m_per_s."},
                {"rule": "and_elim", "from": [1], "statement": "The conduction_speed of unmyelinated_c_fiber is greater than 5 m_per_s."},
            ]},
        },
        {
            "kind": "observation", "form": "informal",
            "text": "Peripheral nerve electrophysiology (Hursh 1939; Erlanger & Gasser): 10 um mammalian myelinated A-alpha motor axon conduction velocity = 60.0 +/- 5.0 m/s.",
            "measured": {"quantity": "conduction_speed", "value": "60.0", "unit": "m/s", "uncertainty": "5.0"},
            "conditions": "mammalian peripheral myelinated A-alpha axon, ~10 um diameter, 37 C",
        },
        {
            "kind": "observation", "form": "informal",
            "text": "Peripheral nerve electrophysiology (Erlanger & Gasser): 1 um mammalian unmyelinated C-fiber conduction velocity = 1.0 +/- 0.3 m/s.",
            "measured": {"quantity": "conduction_speed", "value": "1.0", "unit": "m/s", "uncertainty": "0.3"},
            "conditions": "mammalian peripheral unmyelinated C-fiber, ~1 um diameter, 37 C",
        },
        {
            "kind": "hypothesis", "form": "informal",
            "text": "Measured A-alpha conduction velocity (60.0 +/- 5.0 m/s) exceeds 50 m/s, supporting the myelinated prediction.",
            "from": ["#17"],
            "evidence": {"observation": "#17", "hypothesis": "#15", "relation": "supports", "method": "computed"},
        },
        {
            "kind": "hypothesis", "form": "informal",
            "text": "Measured C-fiber conduction velocity (1.0 +/- 0.3 m/s) falls well below 5 m/s, contradicting the unmyelinated prediction and blaming linear_hursh_conduction_frame (unmyelinated conduction scales as sqrt(diameter), not linearly).",
            "from": ["#18"],
            "evidence": {"observation": "#18", "hypothesis": "#16", "relation": "contradicts", "method": "computed"},
        },
        # Open testable prediction for myelinated A-delta fibers
        {
            "kind": "hypothesis", "form": "informal",
            "from": ["#14", "#17"],
            "text": "In mammalian myelinated A-delta fibers of 4 um diameter at 37 C, conduction velocity falls between 18 m/s and 28 m/s under Hursh linear scaling.",
            "prediction": {"quantity": "a_delta_conduction_speed", "min": "18", "max": "28", "unit": "m/s"},
        },
        # Open unverified FEL derivation: synaptic conductance G = 10 nS -> R = 100 Mohm
        {"kind": "definition", "term": "synaptic_conductance",
         "slots": [{"name": "N", "type": "cortical neuron"}],
         "text": "The synaptic_conductance of a cortical neuron N is a conductance."},
        {
            "kind": "definition", "term": "ohmic_conductance_frame", "subkind": "assumption",
            "text": "The synaptic_conductance of l5_pyramidal_cell is 10 nS and the input_resistance of l5_pyramidal_cell is the quotient of 1 and the synaptic_conductance of l5_pyramidal_cell.",
        },
        {
            "kind": "hypothesis", "form": "fel",
            "text": "The input_resistance of l5_pyramidal_cell is 100 Mohm.",
            "from": ["#23"],
        },
        # Frontier informal neuroscience claims for formalization
        {
            "kind": "hypothesis", "form": "informal", "from": ["#0"],
            "text": "Hodgkin-Huxley conductance model: axonal action potentials arise from voltage-gated Na+ inward currents and delayed K+ outward currents coupled to membrane capacitance.",
        },
        {
            "kind": "hypothesis", "form": "informal", "from": ["#0"],
            "text": "Dopamine reward prediction error (RPE) hypothesis: phasic midbrain dopamine firing encodes temporal-difference reward prediction errors rather than raw reward magnitude.",
        },
        {
            "kind": "hypothesis", "form": "informal", "from": ["#0"],
            "text": "Cross-domain unification bounty (Thermodynamics + Information + Neuroscience): cortical spike transmission operates within a bounded multiple of the Landauer-Shannon thermodynamic energy-per-bit limit; formalizing the shared free-energy / information-rate abstraction should compress metabolic and coding-efficiency predictions jointly.",
            "prediction": {"quantity": "cortical_energy_per_bit_over_landauer", "min": "1e4", "max": "1e9", "unit": "ratio"},
        },
    ], author="seed-neuro", definitions_file="definitions/neuroscience.jsonl")

    # Verify full world model and generate Problem Desk website in site/
    checker = Checker(WM)
    report = checker.run()
    if report is None:
        raise RuntimeError(f"OpenScience_WM check failed: {checker.errors}")
    metrics = compute_metrics(checker, report=report)
    desk = build_desk(checker, report=report)
    site_dir = ROOT / "site"
    site_dir.mkdir(exist_ok=True)
    (site_dir / "index.html").write_text(render_html(desk, metrics), encoding="utf-8")
    (site_dir / "desk.json").write_text(
        json.dumps({"desk": desk, "metrics": metrics}, indent=2, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    print(f"Built {WM} successfully: ACCEPTED")
    print(f"  definitions: {metrics['totals']['active_definitions']} | claims: {metrics['totals']['active_claims']} "
          f"| verified proofs: {metrics['totals']['verified_claims']} | predictions scored: "
          f"{metrics['totals']['predictions_scored']}/{metrics['totals']['predictions']} "
          f"| open desk tasks: {desk['total_tasks']}")


if __name__ == "__main__":
    build()
