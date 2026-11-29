#!/usr/bin/env python3
"""Run the exact standard-library verification suite fail-closed."""

from hashlib import sha256
from pathlib import Path
import subprocess
import sys


sys.dont_write_bytecode = True

ROOT = Path(__file__).resolve().parent


def entry(name, directory, script, output, digest, args=()):
    return {
        "name": name,
        "directory": ROOT / "core" / "checkers" / directory,
        "script": script,
        "output": output,
        "digest": digest,
        "args": tuple(args),
    }


CHECKS = [
    entry("j0-three-c", "j0_three_c", "check_p3C.py", "check_p3C.out", "8ccc409baeb6344a7a741b90bccae065b86a285f03e1498fd604c3e597334c8c"),
    entry("j0-three-c-eis", "j0_three_c", "check_p3C_eis.py", "check_p3C_eis.out", "e88287716aa73dd4610c9d2321a0ab8cdce75c33fb542cb97643a1e7fbd5fa4b", ("1000",)),
    entry("j0-three-d", "j0_three_d", "check_p3D.py", "check_p3D.out", "506547a90bd3fab13e991af96740d136cd367fe2245474fe60285c0ec74e1d0b", ("900",)),
    entry("j0-two-prime-power", "j0_two_prime_power", "check_p2G.py", "check_p2G.out", "2330b003adca2a14e4c289f71e4bb4874cb0747772e30f1c08c010f03030d13f", ("1400",)),
    entry("j0-two-odd", "j0_two_odd", "check_odd_level.py", "check_odd_level.out", "84fda89c82f82f72cc22718b08958c024fdd91d5fbac66fcd952906515ee4fb9"),
    entry("j0-two-twice-odd", "j0_two_twice_odd", "check_twice_odd.py", "check_twice_odd.out", "c99ce8f6b092752de688f91f8e912f22f4c6b0b818cda248a540811db3e89921"),
    entry("j0-two-four", "j0_two_four", "check_divisible_by_four.py", "check_divisible_by_four.out", "b929e52dead337e7d8493257fa4bdba664a13dc402c508ee78496e6002a698e8"),
    entry("j1-prime-cuspidal", "j1_prime", "check_cuspidal.py", "out_check_cuspidal.txt", "34103ab012fa4f6260d2d0692424ade690ef0cf4449bda33afe4000c93cdf8ec"),
    entry("j1-prime-groups", "j1_prime", "check_groups.py", "out_check_groups.txt", "d0845df4979ee1070d5162c1905643f3cef45e9b0b1134de547de9a286a6b146"),
    entry("j1-prime-hecke", "j1_prime", "check_hecke.py", "out_check_hecke.txt", "b0ed513388dc9b7c7631c9b409fb008bfd846803de7623b80210eb3c6493c14d"),
    entry("j1-prime-power-l3", "j1_prime_power", "check_l3.py", "out_check_l3.txt", "dfde087b2abdbe49db8871bf06784f60cfc2d7b7bf5594437313aac4e9d7fe8e"),
    entry("j1-prime-power-nomazur", "j1_prime_power", "check_nomazur.py", "out_check_nomazur.txt", "96d10e0a5b34847033f2442272c4edb5ccc203f88c8578e32d3668e99853306f"),
    entry("j1-prime-power", "j1_prime_power", "check_ppower.py", "out_check_ppower.txt", "6ac343e97c911adde8c437c93ac77652366c5f0cfb81d57169f3afd8b9e2ba3a"),
    entry("j1-prime-power-index", "j1_prime_power", "check_ppower_index.py", "check_ppower_index.out", "64433ec688d42fcdffc9bfb18063360e82785bcc7afe39b721ca4dbb596abc10"),
    entry("j1-prime-power-appendix", "j1_prime_power", "check_ppower_appendix.py", "out_check_ppower_appendix.txt", "09ebddea594aa97f3eb932daec7cee49b5cb43131597fa5c3b5b10bb41024684"),
    entry("paper-j1-orbits", "paper_j1", "check_orbits.py", "check_orbits.out", "1d890dc7758fed9821e6231001aaed09f63c528e0fccfc6a82848be71f02d122"),
    entry("paper-j1-units", "paper_j1", "check_units.py", "check_units.out", "577ae99651f546f89cba9c39a2f2de9c49091cd66dfc1226baaaa97fc22ec76a"),
    entry("paper-j1-x1-49", "paper_j1", "check_x1_49.py", "check_x1_49.out", "2b806f22ca73cdb808bc6ab8482fbfa0e9536aeb8d124aee7c7672c4220e2090"),
    entry("paper-j1-mutation", "paper_j1", "mutation_test.py", "mutation_test.out", "d4c42a76bfe80b981f5aa5ab6b7ee6cf30591e23f480fafea47d8371c8530775", (".",)),
    entry("paper-j0-delta", "paper_j0", "check_deltaA.py", "check_deltaA.out", "f6b61bceab2303771d64ef832937d0b026cf72b28e8aeead1aa0aea36ec4124f"),
    entry("paper-j0-statements", "paper_j0", "stmt_diff.py", "stmt_diff.out", "17bf1572210fc2244a96840019b8db7ed701d73b32b79f1f176332654e1adf25", ("fixtures/v1", "fixtures/v2")),
    entry("paper-j1-delta", "paper_j1", "deltaB_check.py", "deltaB_check.out", "bbc158c94c27639c758e42afab4abcbd8a1301bdc4b9750f62fb2a9167c4dbce"),
    entry("paper-j1-delta-mutation", "paper_j1", "deltaB_mutation.py", "deltaB_mutation.out", "4c123500443ba681fcfb9b74f1aa9da1b5ce7586675ca0ef8e94bfe96cec50ae", (".",)),
    entry("paper-j1-tables", "paper_j1", "deltaB_tables.py", "deltaB_tables.out", "6e4bbf78e2880a238d8b704452eabb819cdccd29d6c9d859d93cea7707482586", ("yang2_excerpt.txt", "dehmz_excerpt.txt")),
    entry("paper-j1-v22-appendix", "paper_j1", "v22_check.py", "v22_check.out", "5902b57c3753e4b6dfd33f4961fb0e49620e4b546c33e0afc1a1b52086719318"),
]


SOURCE_HASHES = {
    "j0_three_c/check_p3C.py": "caf31a6e101522c3eb3c2d3b92a2b6742f31eea8ec69456e515b999b2da8874f",
    "j0_three_c/check_p3C_eis.py": "b4aa30fa081ec9f4f4d4b53aa8808dba79a5ed01fac00453d2fcc39cae045f9a",
    "j0_three_d/check_p3D.py": "bf5ef87dd266e4ffd9fb771828fb8126ebca835d64262430d9e7c40bd4ce227b",
    "j0_two_prime_power/check_p2G.py": "164488baaa321545343b401040841e8c6973ea823cd1d8925c91c4b7146d7bb3",
    "j0_two_odd/check_odd_level.py": "5661a0f827dd0bdbb1874a7078081459a09f62d95778be66c4630482824d02ba",
    "j0_two_twice_odd/check_twice_odd.py": "eeb898a4ca6bf8fb3feb54bda324757c4d0727de1f6d958f56e8a28e21f40155",
    "j0_two_four/check_divisible_by_four.py": "80aa24c1e801c4fc86094dae2cc2ef6e8db6d5f8d68239ffd008eafa1d6bada6",
    "j1_prime/check_cuspidal.py": "790fe897f789a153a5994f2a57a82156c32d06a5bb09802bfab44b92f7d97d93",
    "j1_prime/check_groups.py": "b5b48aff434c5a7bafe8c23a23c9c6a4206f78bd72db17ce4f739a09b1f122c8",
    "j1_prime/check_hecke.py": "a361113335649490a3868d289ea2c9e7ba9c6033028b6868f90c3e85a8978e10",
    "j1_prime_power/check_l3.py": "e44cf9fc2f14158003771c43d98ff255dd0f1aa4dd938acc605946242acb93a7",
    "j1_prime_power/check_nomazur.py": "d1492fd934bfe3e001fb05de6e70cb67e71bbf341107ae7f0a09d289adc7c6e3",
    "j1_prime_power/check_ppower.py": "4028908dd5e961a749dce19c3fecf8558bbe5cacc15cd8cc37d88b4abc6f6f5a",
    "j1_prime_power/check_ppower_index.py": "cd4d70c6bbf80bec1822acb1aa804256ed995888265d37e9f6e7b3656cd652cb",
    "j1_prime_power/check_ppower_appendix.py": "5e2c180b5d240ea0a57cd7d9395ffea77fbb398235930581e975f32e02eea91c",
    "paper_j1/check_orbits.py": "238e1818a41bcc692ccc14024de9aa8e8e07c58f2c2062678508aab76d337ea0",
    "paper_j1/check_units.py": "ee0f2388dee10428243ea843e9658c7c389c8a6f29ad304cd352a2bfc993b771",
    "paper_j1/check_x1_49.py": "1d99511ee57bd6e130ce74b413f307a279c55361cb54d7e112df0a5c840bcef4",
    "paper_j1/mutation_test.py": "ecfbe009ca3ca9892d454628a095d94628bb3759c419904069d0089630e9a9f9",
    "paper_j0/check_deltaA.py": "90b0a36c45e6ac7cba72a70aaf9184121286c248497d84e79c7433aad77dae4e",
    "paper_j0/stmt_diff.py": "7447ef3beb28d2b817c551c1544dec249243ee09c6f3346a834ff11ba95ea881",
    "paper_j1/deltaB_check.py": "831b6cc9edbf092a16f47c5240530623bcdc2f149c2331257cb3bc279c09ca44",
    "paper_j1/deltaB_mutation.py": "65276fe3f38962080c8287c2d6b39fbca499710775d82ece77115762c25d3985",
    "paper_j1/deltaB_tables.py": "09c0668505e987fe639f6597e41879edb9e92d75a9bcebeffc559c5dfc8fcbdc",
    "paper_j1/v22_check.py": "7ea6dd59ea66fc3b4708c6b7ff8077f7a93c3ffcf060f3e1331e1fde2798278f",
}


PINNED_FILES = {
    "paper_j0/fixtures/v1/sec_final.tex": "80dc8bce41040d17556185ba3ed6f56b0ccef80c42b6c672ba9928ec752b1845",
    "paper_j0/fixtures/v1/sec_hecke.tex": "658b07b952a560a467102a3e514e725ad294102375c8fd2b504941008c1576a8",
    "paper_j0/fixtures/v1/sec_intro.tex": "b6538423d467663f64e84b7be6d06ad559e3aeee70e59bf9c137dd4a04e1a24d",
    "paper_j0/fixtures/v1/sec_j1.tex": "215daabf79850da87e9558d0bf35eec4fc327591dc02aba2752d0bc91dde4e2c",
    "paper_j0/fixtures/v1/sec_j1pp.tex": "515469fadde9a4fb19c7990573850cac5aa3ad13f152ca5d791db59276e01f73",
    "paper_j0/fixtures/v1/sec_l2a.tex": "ba45be8efec472221e0d4c6a6da6534f53b86ea56c7dab48e2f26d6c89fd0db7",
    "paper_j0/fixtures/v1/sec_l2b.tex": "697a492453e505dcfcf700bd93bb128b2b80797fc0924400a5445dc3aecd4ba6",
    "paper_j0/fixtures/v1/sec_l2c.tex": "0502500996e7e0b7cfbb480ce0d3732a470b4494fee41c8b9bffb2811dce8ad2",
    "paper_j0/fixtures/v1/sec_l2d.tex": "7818cb958a6841017d959777139a94b4ef33f600618767913da6d26d3cd40414",
    "paper_j0/fixtures/v1/sec_l3a.tex": "215660736f3206f0c97f0e0cd518a5549911a3a43d8450dd61480b0e9653f082",
    "paper_j0/fixtures/v1/sec_l3b.tex": "88bc2306706359a6d3cb69ddd47a2e3c284dea6414a68aec5aec47357c9c820b",
    "paper_j0/fixtures/v1/sec_l5.tex": "b8c21e32ebd9efdac0ecb8f09deb1b82147007202731900ce379e6cc07c8a1d8",
    "paper_j0/fixtures/v1/sec_patterns.tex": "18418e5bc2d7add433fddbe1d150b8f70b3ee4358ed3b6b0572ac68c36e21c50",
    "paper_j0/fixtures/v1/sec_prelim.tex": "23ee281b611215b1603003240b04f81eac6e81b066ca50d25832e4311fbf5ab6",
    "paper_j0/fixtures/v1/sec_roots.tex": "2d34fb083b2c36893da496eb35110cac210617a9f733f4d47e5a266dc0da215c",
    "paper_j0/fixtures/v2/sec_final.tex": "80dc8bce41040d17556185ba3ed6f56b0ccef80c42b6c672ba9928ec752b1845",
    "paper_j0/fixtures/v2/sec_hecke.tex": "0709b97ce02e1038949e2cef0a9adf624b7290e5ee0b4eb288093019fddf296a",
    "paper_j0/fixtures/v2/sec_intro.tex": "9b30484b9025fd21448a6ebc6d717cd9747f77625769360854efa149504afb2f",
    "paper_j0/fixtures/v2/sec_j1.tex": "6df681090418dfc76274c67ebb3b6c575432babfb278a2c10a46afd2c89d3823",
    "paper_j0/fixtures/v2/sec_j1pp.tex": "78bac4e5554f9d30f095a3758523f27f642b9fa2ccc15bd4966d4b10b8046930",
    "paper_j0/fixtures/v2/sec_l2a.tex": "0c770e68e5c79515f492e7b2278760a7beee9ff1ba32220341a41cec6d0d0981",
    "paper_j0/fixtures/v2/sec_l2b.tex": "6fe4978db0f9d5cc2ecfd87b07506ce9c1008d8e584400cd0df6d4c2505f2f5f",
    "paper_j0/fixtures/v2/sec_l2c.tex": "4d07fcdc27d2ebde0b5d344cf17d56b7c07c79762d56ee1f59dab694983218ab",
    "paper_j0/fixtures/v2/sec_l2d.tex": "67fd3cd9a87b5106823f36f96b652d7b38b0aee7a5c0aa4349c6f07dd849e16b",
    "paper_j0/fixtures/v2/sec_l3a.tex": "72bfe5c484fd4edc3ef738274b92c7f261e8a1668642c38a18c11bb840b7bb75",
    "paper_j0/fixtures/v2/sec_l3b.tex": "b2b1853886c29702996f040c3b4f1345c0bfc8f55703e7f953b6735de8092748",
    "paper_j0/fixtures/v2/sec_l5.tex": "cfe401c585852e578818e7afc782f8149b33503800973c2a64d7505d46a4e20a",
    "paper_j0/fixtures/v2/sec_patterns.tex": "a72c8f7ba3441880b605c1ab57e441358436b7e4b78518419334fbbce615d82d",
    "paper_j0/fixtures/v2/sec_prelim.tex": "78fa9e70d1dad79efb10a97dacce6d9f193e2e621f3ac151b3b245313663a563",
    "paper_j0/fixtures/v2/sec_roots.tex": "cddb36299ff3cfb031046d0a110f95412c0690f8f7784d09f5a93f1f59af5472",
    "j0_three_c/eisplus_elliptic.py": "837590e4382524131bdfc4b77dbdd462a1944deb746bb57c2af1eacb505ab7de",
    "j0_three_c/refs/shared/check_cuspidal.py": "494b0ffadcbc7e65a6f91cf06eb60efe6cca1eacbccc3d3e506452d5ad696a76",
    "j0_three_c/refs/shared/check_pointcounts.py": "92ce1a3ab5777be934f22b01bfd9a62522c8afd1858784f511fab29f40c96c54",
    "j0_three_d/eisplus_elliptic.py": "aaa176098a635ee288848dc4df772609728adffe9b012f903500678eda136007",
    "j0_three_d/lib/check_cuspidal.py": "494b0ffadcbc7e65a6f91cf06eb60efe6cca1eacbccc3d3e506452d5ad696a76",
    "j0_three_d/lib/check_pointcounts.py": "92ce1a3ab5777be934f22b01bfd9a62522c8afd1858784f511fab29f40c96c54",
    "j0_two_prime_power/eisplus_elliptic.py": "087c667cad386eeeb584a279edc5b8f7fed081b4b6822a9ee6138f36a68e0380",
    "j0_two_prime_power/lib/check_cuspidal.py": "494b0ffadcbc7e65a6f91cf06eb60efe6cca1eacbccc3d3e506452d5ad696a76",
    "j0_two_prime_power/lib/check_pointcounts.py": "92ce1a3ab5777be934f22b01bfd9a62522c8afd1858784f511fab29f40c96c54",
    "paper_j1/yang2_excerpt.txt": "b583ab453862bfc9d2ebcd778df6c52fd7ecacd4db4692d380832173617c639a",
    "paper_j1/dehmz_excerpt.txt": "05e29e42a0e5a9e15170a0c8eb237fe0f34dc9646e4c3a97372a35c1a6d0d6c8",
}
SOURCE_HASHES.update(PINNED_FILES)


def digest_bytes(data):
    return sha256(data).hexdigest()


def run_one(spec):
    directory = spec["directory"]
    script = directory / spec["script"]
    recorded = directory / spec["output"]
    if not directory.is_dir() or not script.is_file() or not recorded.is_file():
        return False, "missing checker or recorded output"
    source_key = script.relative_to(ROOT / "core" / "checkers").as_posix()
    source_expected = SOURCE_HASHES.get(source_key)
    if source_expected is None:
        return False, "checker source hash is not registered"
    if digest_bytes(script.read_bytes()) != source_expected:
        return False, "checker source hash mismatch"
    expected = spec["digest"]
    recorded_digest = digest_bytes(recorded.read_bytes())
    if recorded_digest != expected:
        return False, "recorded output hash mismatch"
    command = [sys.executable, "-I", "-B"]
    if sys.flags.optimize:
        command.append("-O")
    command.extend([str(script), *spec["args"]])
    try:
        completed = subprocess.run(command, cwd=directory, capture_output=True, check=False)
    except OSError as exc:
        return False, "could not execute: " + type(exc).__name__
    actual = digest_bytes(completed.stdout)
    if completed.returncode != 0:
        return False, "checker exit %d" % completed.returncode
    if actual != expected:
        return False, "checker output hash mismatch"
    if completed.stderr:
        return False, "checker wrote to stderr"
    return True, ""


def main():
    failed = 0
    for source_key, expected in PINNED_FILES.items():
        path = ROOT / "core" / "checkers" / source_key
        if not path.is_file():
            print("FAIL pinned %s: missing file" % source_key)
            failed += 1
        elif digest_bytes(path.read_bytes()) != expected:
            print("FAIL pinned %s: dependency hash mismatch" % source_key)
            failed += 1
    if failed:
        print("RESULT: FAIL")
        return 1
    for spec in CHECKS:
        ok, reason = run_one(spec)
        if ok:
            print("PASS " + spec["name"])
        else:
            print("FAIL " + spec["name"] + ": " + reason)
            failed += 1
    print("RESULT: PASS" if failed == 0 else "RESULT: FAIL")
    return 0 if failed == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
