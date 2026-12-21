"""Build the manuscript from the nine article sources using pdfLaTeX."""
import os, shutil, subprocess, tempfile, re
from pathlib import Path
src = Path(__file__).resolve().parents[1] / 'article'
env = dict(os.environ, SOURCE_DATE_EPOCH='1797811200', FORCE_SOURCE_DATE='1', TZ='UTC')
with tempfile.TemporaryDirectory() as work:
    for source in src.glob('*.tex'):
        shutil.copyfile(source, Path(work) / source.name)
    for _ in range(3):
        p = subprocess.run(['pdflatex', '-no-shell-escape', '-interaction=nonstopmode',
                            '-file-line-error', '-halt-on-error', 'FourPlayers.tex'],
                           cwd=work, env=env, stdout=subprocess.PIPE)
        if p.returncode:
            raise SystemExit(p.stdout.decode(errors='replace')[-2400:])
    log = (Path(work) / 'FourPlayers.log').read_text(errors='replace')
    errors = [s for s in log.splitlines() if re.search(r'^Overfull|^!|Warning.*undefined|LaTeX Warning: Label|multiply defined', s)]
    if errors:
        raise SystemExit('\n'.join(errors))
    shutil.copyfile(Path(work) / 'FourPlayers.pdf', src / 'FourPlayers.pdf')
print('Built article/FourPlayers.pdf')
